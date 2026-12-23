"""Explicit-state model of cross-instance atomic commit.

Each instance is one abstract certifying log. A safe instance emits only
statements its state machine allows; an unsafe one emits any statement of its
own at any time. Every certificate ever made stays in a pool that anyone may
present to anyone at any later time, or never: that is the whole network, so
delay, loss, reordering, duplication and replay are all covered by the choice
of which enabled step runs next. There are no clocks: a deadline passes when
the scheduler says so.

The reachable state space of every configuration is finite and is enumerated
completely, with no depth bound. The bounds are the configuration's: number of
instances, lanes and object versions.

A participant that has locked verifies the lock receipts of all participants
and certifies "conf". The first arbiter commits on the confirmations, and a
later one endorses a commit only with proofs of them. An
outcome certificate has the arbiters' receipts only, and a participant applies
a commit only if it has confirmed.
"""
from collections import deque
from dataclasses import dataclass, field

C, F = "commit", "fail"


@dataclass(frozen=True)
class Lane:
    name: str
    parts: tuple          # participant instances; parts[0] pays the sealer
    arbs: tuple           # arbiters in order
    versions: tuple       # object version each participant must lock


@dataclass(frozen=True)
class Config:
    lanes: tuple
    unsafe: frozenset = frozenset()
    dead: frozenset = frozenset()       # may stop at any point, for ever
    endorser: tuple = ()                # ((participant, co-signer), ...)
    witness: bool = False               # the co-signer follows the object:
                                        # it co-signs locks and outcomes, in order
    owned: bool = False                 # a committed object has left its seller
    escape: str = ""                    # "", "vector" or "X" (fallback arbiter)
    refusal: bool = True                # in the exit, a participant that has
                                        # not locked may refuse for good
    index: bool = False                 # an arbiter commits one lane per
                                        # (participant, object version)
    seal: str = ""                      # "", "own", "final" or "apply"
    a4: bool = False                    # everyone willing, network timely
    # Mutations. Each removes one rule of the protocol.
    lock_timeout: bool = False          # a participant may unlock by itself
    unordered: bool = False             # every arbiter decides by itself
    last_only: bool = False             # only the last arbiter is checked
    quorum: int = 0                     # with `unordered`: this many suffice
    no_receipts: bool = False           # participants confirm without checking
                                        # the lock receipts
    unversioned: bool = False           # founding record omits the version
    output_only: frozenset = frozenset()  # instances that apply with no lock
    forget: bool = False                # an arbiter prunes its outcomes
    refuse_old: bool = False            # an arbiter may stop answering for a
                                        # lane whose deadline has passed
    lock_by: bool = False               # a participant stops taking locks for
                                        # a lane at a height of its own chain
    lose_settled: bool = False          # in the exit, a participant does not
                                        # remember which lanes it settled
    max_version: int = 1

    def safe(self, i):
        return i not in self.unsafe

    def live(self, i):
        return i not in self.dead


# Local state of a participant: (version, lock, frozen, history, confirmed).
# `history` is the tuple of (lane, outcome) applied. Unsafe ones have none.
@dataclass(frozen=True)
class State:
    certs: frozenset
    parts: tuple
    arbs: tuple            # ((arbiter, lane), outcome) decided and remembered
    expired: frozenset     # lanes whose deadline has passed, and pairs
                           # (participant, lane) past the last lock height


def participants(cfg):
    return tuple(sorted({p for l in cfg.lanes for p in l.parts}))


def initial(cfg):
    return State(frozenset(), tuple((p, (0, None, False, (), False)) for p in
                 participants(cfg) if cfg.safe(p)), (), frozenset())


# --- what a verifier accepts ------------------------------------------------

def lock_ok(cfg, certs, l, p):
    if p in cfg.output_only:
        return True
    v = l.versions[l.parts.index(p)]
    if ("lock", p, l.name, v) not in certs:
        return False
    return all(("colock", e, p, l.name, v) in certs
               for q, e in cfg.endorser if q == p)


def locks_ok(cfg, certs, l):
    return all(lock_ok(cfg, certs, l, p) for p in l.parts)


def confirmed_ok(cfg, certs, l):
    """Every participant has confirmed. One that only creates an output has
    no lock and confirms nothing."""
    return all(p in cfg.output_only or ("conf", p, l.name) in certs
               for p in l.parts)


def prefix_ok(cfg, certs, l, o, upto):
    """The first `upto` arbiters certified o. An arbiter that decides itself
    (`upto` = 0) needs the confirmations for a commit."""
    if upto == 0:
        return o == F or confirmed_ok(cfg, certs, l)
    arbs = l.arbs[:upto]
    if cfg.last_only:
        arbs = arbs[-1:]
    return all(("dec", r, l.name, o) in certs for r in arbs)


def arbiter_ok(cfg, certs, l, o, i):
    """What the arbiter with index i needs to certify o."""
    return prefix_ok(cfg, certs, l, o, i) and (
        o == F or confirmed_ok(cfg, certs, l))


def final_ok(cfg, certs, l, o):
    if cfg.quorum:
        return cfg.quorum <= sum(
            ("dec", r, l.name, o) in certs for r in l.arbs)
    return prefix_ok(cfg, certs, l, o, len(l.arbs))


def escape_ok(cfg, certs, l, o):
    """The cooperative exit, open to a frozen participant."""
    if not cfg.escape:
        return False
    left = all(any((w, p, l.name) in certs for w in ("frozen", "left"))
               for p in l.parts)
    if o == F:
        good = all(("frozen", p, l.name) in certs for p in l.parts)
    else:
        good = left and any(("left", p, l.name) in certs for p in l.parts)
    good = good and (o == F or final_ok(cfg, certs, l, C))
    # A participant that left with "fail" shows that certificate instead.
    if o == F and not good:
        good = left and final_ok(cfg, certs, l, F)
    if cfg.escape == "X":
        good = good and ("dec", "X", l.name, o) in certs
    return good


# --- steps ------------------------------------------------------------------

def steps(cfg, s):
    """Yield (label, next state, obligatory). An obligatory step belongs to a
    live instance and, once the network is stable, is eventually taken."""
    out = []
    parts, arbs = dict(s.parts), dict(s.arbs)

    def go(label, must, add=(), part=None, arb=None, expire=None):
        ps = s.parts
        if part:
            ps = tuple(sorted({**parts, part[0]: part[1]}.items()))
        ar = s.arbs
        if arb:
            ar = tuple(sorted({**arbs, arb[0]: arb[1]}.items()))
        n = State(s.certs | frozenset(add), ps, ar,
                  s.expired | ({expire} if expire else frozenset()))
        if n != s:
            out.append((label, n, must))

    for l in cfg.lanes:
        T = l.name
        # Participants.
        for j, p in enumerate(l.parts):
            v0 = l.versions[j]
            if cfg.safe(p):
                ver, lock, frozen, hist, conf = parts[p]
                live = cfg.live(p)
                right = ver == v0 or cfg.unversioned
                refused = (T, "refused") in hist
                gone = cfg.owned and any(o == C for _, o in hist)
                if lock is None and right and ver < cfg.max_version \
                        and not refused and not gone \
                        and (p, T) not in s.expired \
                        and p not in cfg.output_only:
                    go(f"{p} locks its object at v{ver} for {T}", cfg.a4,
                       [("lock", p, T, v0)], part=(p, (ver, T, False, hist, False)))
                if lock == T and not conf and (
                        cfg.no_receipts or locks_ok(cfg, s.certs, l)):
                    go(f"{p} confirms {T}", live, [("conf", p, T)],
                       part=(p, (ver, lock, frozen, hist, True)))
                for o in (C, F):
                    label = None
                    if p in cfg.output_only:
                        if o == C and final_ok(cfg, s.certs, l, o) \
                                and len(hist) < 2:
                            label = f"{p} creates its output on {T}'s commit"
                    elif lock == T and (o == F or conf):
                        if not frozen and final_ok(cfg, s.certs, l, o):
                            label = f"{p} applies {o} for {T}"
                        elif frozen and escape_ok(cfg, s.certs, l, o):
                            label = f"{p} applies {o} for {T} by the exit"
                    if label:
                        add = [("applied", p, T, o)]
                        if cfg.escape and not frozen:
                            add.append(("left", p, T))
                        go(label, live, add,
                           part=(p, (ver + 1, None, False,
                                     hist + ((T, o),), False)))
                if cfg.escape and lock == T and not frozen:
                    go(f"{p} freezes {T}", live, [("frozen", p, T)],
                       part=(p, (ver, lock, True, hist, conf)))
                settled = any(t == T for t, _ in hist)
                if cfg.escape and cfg.refusal and lock != T and not refused \
                        and (not settled or cfg.lose_settled):
                    # Its certificate reads as "frozen": T is over here.
                    asked = any(("frozen", q, T) in s.certs for q in l.parts)
                    go(f"{p} refuses {T}", live and asked, [("frozen", p, T)],
                       part=(p, (ver, lock, frozen, hist + ((T, "refused"),),
                                 conf)))
                if lock is None and ver == v0 and not refused and not gone \
                        and p not in cfg.output_only \
                        and (p, T) not in s.expired \
                        and final_ok(cfg, s.certs, l, F):
                    add = [("applied", p, T, F)]
                    if cfg.escape:
                        add.append(("left", p, T))
                    go(f"{p} applies fail for {T} without a lock", False, add,
                       part=(p, (ver + 1, None, False, hist + ((T, F),), False)))
                if cfg.lock_by and (p, T) not in s.expired:
                    go(f"{p} passes the last height at which it locks for {T}",
                       False, expire=(p, T))
                if cfg.lock_timeout and lock == T:
                    go(f"{p} times out and unlocks {T}", False,
                       [("applied", p, T, F)],
                       part=(p, (ver + 1, None, False, hist + ((T, F),), False)))
            else:
                say = [("lock", p, T, v0), ("conf", p, T)]
                if cfg.escape:
                    say += [("frozen", p, T), ("left", p, T)]
                for c in say:
                    go(f"unsafe {p} certifies {c[0]} for {T}", False, [c])
            for q, e in cfg.endorser:
                if q != p:
                    continue
                if cfg.witness and cfg.safe(e):
                    ever, elock, sold = arbs.get((e, p), (0, None, False))
                    if ("lock", p, T, v0) in s.certs and ever == v0 \
                            and elock is None and not sold:
                        go(f"{e} co-signs {p}'s lock for {T}", cfg.live(e),
                           [("colock", e, p, T, v0)],
                           arb=((e, p), (ever, T, False)))
                    for o in (C, F):
                        if elock == T and final_ok(cfg, s.certs, l, o):
                            go(f"{e} co-signs {o} of {T} on {p}'s object",
                               cfg.live(e), [("coapply", e, p, T, o)],
                               arb=((e, p), (ever + 1, None, o == C)))
                    continue
                if ("lock", p, T, v0) not in s.certs:
                    continue
                key = (e, p, v0)
                if not cfg.safe(e):
                    go(f"unsafe {e} endorses {p}'s lock for {T}", False,
                       [("colock", e, p, T, v0)])
                elif key not in arbs:
                    go(f"{e} endorses {p}'s lock for {T}", cfg.live(e),
                       [("colock", e, p, T, v0)], arb=(key, T))
        # Deadline, in the first arbiter's blocks.
        if T not in s.expired:
            go(f"deadline of {T} passes", cfg.live(l.arbs[0]), expire=T)
        # Arbiters.
        for i, r in enumerate(l.arbs):
            first = i == 0 or cfg.unordered
            decided = arbs.get((r, T))
            for o in (C, F):
                before = arbiter_ok(cfg, s.certs, l, o,
                                    0 if first else i)
                if first:
                    enabled = before and (o == C) == (T not in s.expired)
                    if cfg.index and o == C and any(
                            arbs.get((r, u.name)) == C and
                            set(zip(u.parts, u.versions)) &
                            set(zip(l.parts, l.versions))
                            for u in cfg.lanes if u != l):
                        enabled = False
                else:
                    enabled = before
                if cfg.safe(r):
                    if decided is None and enabled:
                        verb = "decides" if first else "endorses"
                        go(f"{r} {verb} {o} for {T}", cfg.live(r),
                           [("dec", r, T, o)], arb=((r, T), o))
                else:
                    said = any(("dec", r, T, x) in s.certs and arbiter_ok(
                        cfg, s.certs, l, x, i) for x in (C, F))
                    owes = enabled and not said and cfg.live(r)
                    go(f"unsafe {r} certifies {o} for {T}", owes,
                       [("dec", r, T, o)])
            if cfg.forget and decided and T in s.expired:
                n = tuple((k, v) for k, v in s.arbs if k != (r, T))
                out.append((f"{r} prunes its record of {T}",
                            State(s.certs, s.parts, n, s.expired), False))
            if cfg.refuse_old and cfg.safe(r) and decided is None \
                    and T in s.expired:
                go(f"{r} stops answering for {T}", False,
                   arb=((r, T), "closed"))
            # Release of the payload key sealed to this arbiter's commit.
            if cfg.seal in ("own", "final"):
                if not cfg.safe(r):
                    go(f"unsafe {r} releases the commit key of {T}", False,
                       [("rel", r, T)])
                elif cfg.seal == "own" and decided == C or \
                        cfg.seal == "final" and decided == C and \
                        final_ok(cfg, s.certs, l, C):
                    go(f"{r} releases the commit key of {T}", cfg.live(r),
                       [("rel", r, T)])
        if cfg.escape == "X":
            for o in (C, F):
                ready = escape_ok(
                    Config(cfg.lanes, escape="vector"), s.certs, l, o)
                if not cfg.safe("X"):
                    go(f"unsafe X certifies {o} for {T}", False,
                       [("dec", "X", T, o)])
                elif ready and ("X", T) not in arbs:
                    go(f"X decides {o} for {T}", cfg.live("X"),
                       [("dec", "X", T, o)], arb=(("X", T), o))
    if cfg.a4 and any(m for a, _, m in out if not a.startswith("deadline")):
        out = [x for x in out if not x[0].startswith("deadline")]
    return out


# --- properties -------------------------------------------------------------

def opened(cfg, s, l):
    if cfg.seal in ("own", "final"):
        return all(("rel", r, l.name) in s.certs for r in l.arbs)
    if cfg.seal == "apply":
        return ("applied", l.parts[0], l.name, C) in s.certs
    return False


def contradictions(cfg, certs):
    """Instances with two statements no single valid chain contains, found
    from the certificates alone."""
    bad = set()
    byver = {}
    for c in certs:
        if c[0] == "dec" and ("dec", c[1], c[2], C if c[3] == F else F) in certs:
            bad.add(c[1])
        if c[0] == "frozen" and ("left",) + c[1:] in certs:
            bad.add(c[1])
        if c[0] == "lock":
            byver.setdefault((c[1], c[3]), set()).add(c[2])
        if c[0] == "colock":
            byver.setdefault((c[1], c[2], c[4]), set()).add(c[3])
    if not cfg.unversioned:
        bad |= {k[0] for k, v in byver.items() if len(v) > 1}
    return bad


def check(cfg, s, quiet):
    """Names of the properties this state violates."""
    bad = []
    parts = dict(s.parts)
    for l in cfg.lanes:
        T = l.name
        got = {p: [o for t, o in parts[p][3]
                   if t == T and o in (C, F)]
               for p in l.parts if cfg.safe(p)}
        outs = {o for v in got.values() for o in v}
        if len(outs) > 1:
            bad.append("A1")
        if any(len(v) > 1 for v in got.values()):
            bad.append("ONCE")
        if C in outs:
            for j, p in enumerate(l.parts):
                if p not in cfg.output_only and \
                        ("lock", p, T, l.versions[j]) not in s.certs:
                    bad.append("A2")
        if quiet and any(cfg.live(p) and parts[p][1] == T for p in got):
            bad.append("A3")
        if cfg.a4 and quiet and any(v != [C] for v in got.values()):
            bad.append("A4")
        if cfg.seal and opened(cfg, s, l):
            pays = l.parts[0]
            if cfg.safe(pays) and F in got[pays]:
                bad.append("SEAL-LOST")
            if not final_ok(cfg, s.certs, l, C):
                bad.append("SEAL-EARLY")
    # One object sold twice: two lanes both commit on one version of it or,
    # when a committed object leaves its seller, on any two versions.
    for p in participants(cfg):
        sold = {}
        for l in cfg.lanes:
            if p in l.parts:
                v = 0 if cfg.owned else l.versions[l.parts.index(p)]
                if any(("applied", q, l.name, C) in s.certs for q in l.parts
                       if q != p and cfg.safe(q)):
                    sold.setdefault(v, []).append(l.name)
        if any(len(x) > 1 for x in sold.values()):
            bad.append("DOUBLE-SALE")
    guilty = contradictions(cfg, s.certs)
    if guilty - cfg.unsafe:
        bad.append("FRAMED")
    if {"A1", "DOUBLE-SALE"} & set(bad) and not guilty:
        bad.append("NO-EVIDENCE")
    return bad


@dataclass
class Result:
    states: int = 0
    edges: int = 0
    depth: int = 0
    violated: dict = field(default_factory=dict)   # property -> shortest trace
    counts: dict = field(default_factory=dict)
    finals: set = field(default_factory=set)
    convicted: list = field(default_factory=list)  # one set per A1 state


def explore(cfg):
    r = Result()
    s0 = initial(cfg)
    parent = {s0: None}
    dist = {s0: 0}
    todo = deque([s0])
    while todo:
        s = todo.popleft()
        nexts = steps(cfg, s)
        quiet = not any(m for _, _, m in nexts)
        r.states += 1
        r.edges += len(nexts)
        r.depth = max(r.depth, dist[s])
        bad = set(check(cfg, s, quiet))
        for b in bad:
            r.counts[b] = r.counts.get(b, 0) + 1
            r.violated.setdefault(b, trace(parent, s))
        if "A1" in bad:
            r.convicted.append(frozenset(contradictions(cfg, s.certs)))
        if quiet:
            r.finals.add(tuple((p, st[3]) for p, st in s.parts))
        for label, n, _ in nexts:
            if n not in parent:
                parent[n] = (s, label)
                dist[n] = dist[s] + 1
                todo.append(n)
    return r


def trace(parent, s):
    out = []
    while parent[s]:
        s, label = parent[s]
        out.append(label)
    return out[::-1]
