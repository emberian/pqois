"""A roster change in the middle of a lane, and a chain of roster changes.

Part 1, `explore`. Two participants P1, P2 and one arbiter R run the
single-arbiter protocol with confirmations. P1 and R may each hand off once, from epoch 1 to
epoch 2, at any point of the lane, and may stop for good after it. Every
instance is safe while its roster serves. After a hand-off the retired roster
may be corrupted, and then certifies anything in the name of epoch 1. Each
verifier holds, per foreign instance, the epoch it has recorded, starting from
the anchor in the founding record (epoch 1).

  rule "none"    a receipt of either epoch is accepted at any time
  rule "track"   a verifier accepts only the epoch it has recorded
  rule "fence"   as "track", and a retired roster stays honest until every
                 verifier in the lane has recorded its hand-off
  rule "window"  as "track"; a retired roster stays honest until the window
                 closes, and after that a verifier acts only on an anchor
                 that is current (obtained out of band)

`closing`: a verifier that has recorded a hand-off also accepts a statement
that it is shown to be under the closing digest of the old epoch. Without it a
statement of epoch 1 has to be certified again by the roster of epoch 2.
"A3" is a live participant that stays locked because R never decided,
"BLOCKED" one that stays locked although R has decided.

Part 2, `joiners`. One instance hands off several times. Two verifiers and one
honest member of each later roster follow the hand-offs, each from a true
anchor at any epoch and from any time on. A roster that is not corrupted
certifies on the history that its honest member has recorded. A corrupted one
certifies anything. The violation is a verifier that accepts, or follows, a
history that is not the true one.

  protect "verifiers"  roster e stays honest while a verifier has e as its
                       newest epoch
  protect "next"       the same for an honest member of roster e + 1 as well
  protect "later"      the same for an honest member of any later roster
  bind                 a finality message of epoch e carries the closing digest
                       of epoch e - 1, and a follower counts only messages with
                       the digest that it has recorded

The protection is a hypothesis on whole runs. A run in which a protected
follower reaches an epoch whose roster is already corrupted is outside it and
is cut there.
"""
from collections import deque

C, F, K = "commit", "fail", "confirmed"
HANDS = ("P1", "R")
VIEWS = (("R", "P1"), ("P2", "P1"), ("P1", "R"), ("P2", "R"))


def steps(rule, s, closing, stop):
    ep, cor, known, shut, pool, part, dec, expired, dead = s
    ep, cor, known, part = dict(ep), dict(cor), dict(known), dict(part)

    def mk(ep=ep, cor=cor, known=known, shut=shut, pool=pool, part=part,
           dec=dec, expired=expired, dead=dead):
        return (tuple(sorted(ep.items())), tuple(sorted(cor.items())),
                tuple(sorted(known.items())), shut, frozenset(pool),
                tuple(sorted(part.items())), dec, expired, dead)

    def epoch(x):
        return ep.get(x, 1)

    # A pool entry is (instance, epoch, statement, genuine). A verifier cannot
    # see the last field. It can see whether a statement is under a closing
    # digest that it holds, and only genuine statements are.
    def accepts(v, x, what):
        for (y, e, w, genuine) in pool:
            if y != x or w != what:
                continue
            if rule == "none":
                return True
            if x not in ep:                      # P2 never hands off
                return True
            if closing and genuine and e < known[v, x]:
                return True
            if e != known[v, x]:
                continue
            if rule == "window" and shut and known[v, x] != ep[x]:
                continue
            return True
        return False

    out = []

    def add(who, label, state, must):
        if who not in dead:
            out.append((label, state, must))

    # Hand-offs, their recording, corruption of a retired roster.
    for x in HANDS:
        if ep[x] == 1:
            add(x, f"{x} hands off to epoch 2", mk(ep={**ep, x: 2}), False)
            continue
        if stop == x and x not in dead:
            out.append((f"{x} stops", mk(dead=dead | {x}), False))
        for v, y in VIEWS:
            if y == x and known[v, x] == 1:
                add(v, f"{v} records {x}'s hand-off",
                    mk(known={**known, (v, x): 2}), True)
        free = {"none": True, "track": True, "window": shut,
                "fence": all(known[v, y] == 2 for v, y in VIEWS if y == x)}
        if not cor[x] and free[rule]:
            out.append((f"the retired roster of {x} is corrupted",
                        mk(cor={**cor, x: True}), False))
        if cor[x]:
            for what in (("lock", K) if x == "P1" else (C, F)):
                if (x, 1, what, False) not in pool:
                    out.append((f"the retired roster of {x} certifies {what}",
                                mk(pool=pool | {(x, 1, what, False)}), False))
    if rule == "window" and not shut:
        out.append(("the window closes", mk(shut=True), False))
    # The lane.
    for p, q in (("P1", "P2"), ("P2", "P1")):
        locked, applied = part[p]
        if not locked and not applied:
            add(p, f"{p} locks", mk(
                pool=pool | {(p, epoch(p), "lock", True)},
                part={**part, p: (True, None)}), False)
        if locked and not closing and (p, epoch(p), "lock", True) not in pool:
            add(p, f"{p} certifies its lock again under epoch 2",
                mk(pool=pool | {(p, 2, "lock", True)}), True)
        if locked and not closing and applied == K \
                and (p, epoch(p), K, True) not in pool:
            add(p, f"{p} certifies its confirmation again under epoch 2",
                mk(pool=pool | {(p, 2, K, True)}), True)
        if locked and not applied and accepts(p, q, "lock"):
            add(p, f"{p} confirms", mk(
                pool=pool | {(p, epoch(p), K, True)},
                part={**part, p: (True, K)}), True)
        if locked and applied in (None, K):
            for o in (C, F):
                if accepts(p, "R", o) and (o == F or applied == K):
                    add(p, f"{p} applies {o}",
                        mk(part={**part, p: (True, o)}), True)
    if not expired:
        add("R", "the deadline passes", mk(expired=True), True)
    if dec is None:
        if not expired and accepts("R", "P1", K) \
                and accepts("R", "P2", K):
            add("R", "R decides commit",
                mk(pool=pool | {("R", ep["R"], C, True)}, dec=C), True)
        if expired:
            add("R", "R decides fail",
                mk(pool=pool | {("R", ep["R"], F, True)}, dec=F), True)
    elif not closing and ("R", ep["R"], dec, True) not in pool:
        add("R", f"R certifies {dec} again under epoch 2",
            mk(pool=pool | {("R", 2, dec, True)}), True)
    return [(a, n, m) for a, n, m in out if n != s]


def search(s0, succ, check):
    parent, todo, found = {s0: None}, deque([s0]), {}
    while todo:
        s = todo.popleft()
        nexts = succ(s)
        for b in check(s, not any(m for _, _, m in nexts)):
            found.setdefault(b, s)
        for label, t, _ in nexts:
            if t not in parent:
                parent[t] = (s, label)
                todo.append(t)
    traces = {}
    for b, s in found.items():
        path = []
        while parent[s]:
            s, label = parent[s]
            path.append(label)
        traces[b] = path[::-1]
    return len(parent), traces


def explore(rule, closing=True, stop=None):
    """`stop`: this instance may stop for good after its hand-off."""
    s0 = (tuple((x, 1) for x in HANDS), tuple((x, False) for x in HANDS),
          tuple(sorted((v, 1) for v in VIEWS)), False, frozenset(),
          (("P1", (False, None)), ("P2", (False, None))), None, False,
          frozenset())

    def check(s, quiet):
        part, dead = dict(s[5]), s[8]
        got = {p: part[p][1] for p in part if part[p][1] in (C, F)}
        if len(set(got.values())) > 1:
            yield "A1"
        if C in got.values() and not all(part[p][0] for p in part):
            yield "A2"
        if quiet and any(lk and ap in (None, K) and p not in dead
                         for p, (lk, ap) in part.items()):
            yield "BLOCKED" if s[6] else "A3"
    return search(s0, lambda s: steps(rule, s, closing, stop), check)


def joiners(epochs, protect, bind):
    """State: the current epoch; corrupted rosters; per follower None or its
    newest epoch and whether the history it has recorded is the true one."""
    who = ("V1", "V2") + tuple(f"M{e}" for e in range(2, epochs + 1))
    role = {w: 0 if w[0] == "V" else int(w[1:]) for w in who}

    def protected(w, e):
        return not role[w] or protect == "later" and role[w] > e \
            or protect == "next" and role[w] == e + 1

    def certifies(cor, pos, e, history, carried):
        """Is there a certificate of roster e on a history, true or not, that
        carries the closing digest of the history `carried`?"""
        if e in cor:
            return True
        if e == 1:
            return history and carried
        m = pos[f"M{e}"]
        return m == (e, history) and carried == history

    def acceptable(cor, pos, at, history):
        """to a follower at (epoch, own history)"""
        if not at[1] and not history:
            return True                     # it follows a roster of a forger
        return any(certifies(cor, pos, at[0], history, x)
                   for x in ((at[1],) if bind else (True, False)))

    def succ(s):
        now, cor, at = s
        pos, out = dict(at), []

        def put(w, x):
            return tuple(sorted({**pos, w: x}.items()))
        if now < epochs:
            out.append((f"roster {now} hands off", (now + 1, cor, at), False))
        for e in range(1, now):
            if e not in cor and not any(x and x[0] == e and protected(w, e)
                                        for w, x in at):
                out.append((f"retired roster {e} is corrupted",
                            (now, cor | {e}, at), False))
        for w, x in at:
            last = role[w] or epochs
            if x is None:
                for e in range(1, min(now, last) + 1):
                    if not (e in cor and protected(w, e)):
                        out.append((f"{w} starts at epoch {e}",
                                    (now, cor, put(w, (e, True))), False))
                continue
            e = x[0]
            if e == last or e + 1 in cor and protected(w, e + 1):
                continue
            for history in (True, False):
                if history and not (x[1] and now > e):
                    continue
                if history or acceptable(cor, pos, x, False):
                    out.append((f"{w} records a {'true' if history else 'false'}"
                                f" hand-off of epoch {e}",
                                (now, cor, put(w, (e + 1, history))), False))
        return out

    def check(s, quiet):
        pos = dict(s[2])
        for w in ("V1", "V2"):
            if pos[w] and (not pos[w][1]
                           or acceptable(s[1], pos, pos[w], False)):
                yield "TWO CHAINS"
                return
    return search((1, frozenset(), tuple((w, None) for w in sorted(who))),
                  succ, check)
