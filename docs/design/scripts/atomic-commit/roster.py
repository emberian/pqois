"""A roster change in the middle of a lane, and a chain of roster changes.

Part 1, `explore`. Two participants P1, P2 and one arbiter R run the
single-arbiter protocol. P1 and R may each hand off once, from epoch 1 to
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

Part 2, `joiners`. One instance hands off twice. Verifiers and the honest
members of rosters 2 and 3 follow the hand-offs from an anchor at epoch 1. A
corrupted roster can hand off to a false history. The accepted statements of
epoch 3 must lie on one chain.

  rule "next"    roster e stays honest while a verifier or an honest member
                 of roster e + 1 has e as its newest epoch
  rule "later"   the same for an honest member of any later roster

The rule is a hypothesis on whole runs. A run in which a follower that the
rule protects reaches an epoch whose roster is already corrupted is outside it
and is cut there.
"""
from collections import deque

C, F = "commit", "fail"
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
            for what in (("lock",) if x == "P1" else (C, F)):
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
        if locked and not applied:
            for o in (C, F):
                if accepts(p, "R", o) and (o == F or accepts(p, q, "lock")):
                    add(p, f"{p} applies {o}",
                        mk(part={**part, p: (True, o)}), True)
    if not expired:
        add("R", "the deadline passes", mk(expired=True), True)
    if dec is None:
        if not expired and accepts("R", "P1", "lock") \
                and accepts("R", "P2", "lock"):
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
    """`stop`: P1 may stop for good after its hand-off."""
    s0 = (tuple((x, 1) for x in HANDS), tuple((x, False) for x in HANDS),
          tuple(sorted((v, 1) for v in VIEWS)), False, frozenset(),
          (("P1", (False, None)), ("P2", (False, None))), None, False,
          frozenset())

    def check(s, quiet):
        part, dead = dict(s[5]), s[8]
        got = {p: part[p][1] for p in part if part[p][1]}
        if len(set(got.values())) > 1:
            yield "A1"
        if C in got.values() and not all(part[p][0] for p in part):
            yield "A2"
        if quiet and any(lk and not ap and p not in dead
                         for p, (lk, ap) in part.items()):
            yield "A3"
    return search(s0, lambda s: steps(rule, s, closing, stop), check)


def joiners(rule):
    """State: the epoch last handed off to; corrupted rosters; per follower
    its newest epoch and whether its history is the true one; the chains on
    which roster 3 has certified a statement; the chains accepted from it."""
    who = ("V1", "V2", "M2", "M3")   # verifiers, honest members of 2 and of 3
    s0 = (1, frozenset(), tuple((w, (1, True)) for w in who), frozenset(),
          frozenset())

    def guard(e):
        if rule == "later":
            return ["V1", "V2"] + [f"M{j}" for j in range(e + 1, 4)]
        return ["V1", "V2", f"M{e + 1}"]

    def succ(s):
        now, cor, at, signed, taken = s
        pos, out = dict(at), []

        def at_with(w, x):
            return tuple(sorted({**pos, w: x}.items()))
        if now < 3:
            out.append((f"roster {now} hands off", (now + 1, cor, at, signed,
                                                    taken), False))
        for e in range(1, now):
            if e not in cor and not any(pos[w][0] == e for w in guard(e)):
                out.append((f"retired roster {e} is corrupted",
                            (now, cor | {e}, at, signed, taken), False))
        for w in who:
            e, true = pos[w]
            barred = e + 1 in cor and w in guard(e + 1)
            if e < 3 and (w != "M2" or e < 2) and not barred:
                if true and now > e:
                    out.append((f"{w} records the hand-off of roster {e}",
                                (now, cor, at_with(w, (e + 1, True)), signed,
                                 taken), False))
                # A false roster hands off as it is told.
                if not true or e in cor:
                    out.append((f"{w} records a false hand-off of epoch {e}",
                                (now, cor, at_with(w, (e + 1, False)), signed,
                                 taken), False))
        if pos["M3"][0] == 3:
            x = pos["M3"][1]
            if x not in signed:
                out.append((f"roster 3 certifies on the "
                            f"{'true' if x else 'false'} history",
                            (now, cor, at, signed | {x}, taken), False))
        for w in ("V1", "V2"):
            for x in signed:
                if pos[w][0] == 3 and (w, x) not in taken:
                    out.append((f"{w} accepts it", (now, cor, at, signed,
                                taken | {(w, x)}), False))
        return out

    def check(s, quiet):
        pos = dict(s[2])
        if any(pos[w][1] != x for w, x in s[4]):
            yield "TWO CHAINS"
    return search(s0, succ, check)
