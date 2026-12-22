"""A roster change in the middle of a lane.

Two participants P1, P2 and one arbiter R run the single-arbiter protocol.
P1 and R may each hand off once, from epoch 1 to epoch 2, at any point of the
lane. Every instance is safe while its roster serves. After a hand-off the
retired roster may be corrupted, and then certifies anything in the name of
epoch 1. Each verifier holds, per foreign instance, the epoch it has recorded,
starting from the anchor in the founding record (epoch 1).

  rule "none"    a receipt of either epoch is accepted at any time
  rule "track"   a verifier accepts only the epoch it has recorded
  rule "fence"   as "track", and a retired roster stays honest until every
                 verifier in the lane has recorded its hand-off
  rule "window"  as "track"; a retired roster stays honest until the window
                 closes, and after that a verifier acts only on an anchor
                 that is current (obtained out of band)

Checked in every reachable state: agreement, and that commit is applied only
if both participants really locked. Checked where no owed step is left: no
locked participant is still waiting.
"""
from collections import deque

C, F = "commit", "fail"
HANDS = ("P1", "R")
VIEWS = (("R", "P1"), ("P2", "P1"), ("P1", "R"), ("P2", "R"))


def steps(rule, s):
    ep, cor, known, shut, pool, part, dec, expired = s
    ep, cor, known, part = dict(ep), dict(cor), dict(known), dict(part)

    def mk(ep=ep, cor=cor, known=known, shut=shut, pool=pool, part=part,
           dec=dec, expired=expired):
        return (tuple(sorted(ep.items())), tuple(sorted(cor.items())),
                tuple(sorted(known.items())), shut, frozenset(pool),
                tuple(sorted(part.items())), dec, expired)

    def epoch(x):
        return ep.get(x, 1)

    def accepts(v, x, what):
        for e in (1, 2):
            if (x, e, what) not in pool:
                continue
            if rule == "none":
                return True
            if x not in ep:                      # P2 never hands off
                return e == 1
            if e != known[v, x]:
                continue
            if rule == "window" and shut and known[v, x] != ep[x]:
                continue
            return True
        return False

    out = []
    # Hand-offs, their recording, corruption of a retired roster.
    for x in HANDS:
        if ep[x] == 1:
            out.append((f"{x} hands off to epoch 2", mk(ep={**ep, x: 2}), False))
            continue
        for v, y in VIEWS:
            if y == x and known[v, x] == 1:
                out.append((f"{v} records {x}'s hand-off",
                            mk(known={**known, (v, x): 2}), True))
        free = {"none": True, "track": True, "window": shut,
                "fence": all(known[v, y] == 2 for v, y in VIEWS if y == x)}
        if not cor[x] and free[rule]:
            out.append((f"the retired roster of {x} is corrupted",
                        mk(cor={**cor, x: True}), False))
        if cor[x]:
            for what in (("lock",) if x == "P1" else (C, F)):
                if (x, 1, what) not in pool:
                    out.append((f"the retired roster of {x} certifies {what}",
                                mk(pool=pool | {(x, 1, what)}), False))
    if rule == "window" and not shut:
        out.append(("the window closes", mk(shut=True), False))
    # The lane.
    for p, q in (("P1", "P2"), ("P2", "P1")):
        locked, applied = part[p]
        if not locked and not applied:
            out.append((f"{p} locks", mk(
                pool=pool | {(p, epoch(p), "lock")},
                part={**part, p: (True, None)}), False))
        if locked and (p, epoch(p), "lock") not in pool:
            out.append((f"{p} certifies its lock again under epoch 2",
                        mk(pool=pool | {(p, 2, "lock")}), True))
        if locked and not applied:
            for o in (C, F):
                if accepts(p, "R", o) and (o == F or accepts(p, q, "lock")):
                    out.append((f"{p} applies {o}",
                                mk(part={**part, p: (True, o)}), True))
    if not expired:
        out.append(("the deadline passes", mk(expired=True), True))
    if dec is None:
        if not expired and accepts("R", "P1", "lock") \
                and accepts("R", "P2", "lock"):
            out.append(("R decides commit",
                        mk(pool=pool | {("R", ep["R"], C)}, dec=C), True))
        if expired:
            out.append(("R decides fail",
                        mk(pool=pool | {("R", ep["R"], F)}, dec=F), True))
    elif ("R", ep["R"], dec) not in pool:
        out.append((f"R certifies {dec} again under epoch 2",
                    mk(pool=pool | {("R", 2, dec)}), True))
    return [(a, n, m) for a, n, m in out if n != s]


def explore(rule):
    s0 = (tuple((x, 1) for x in HANDS), tuple((x, False) for x in HANDS),
          tuple(sorted((v, 1) for v in VIEWS)), False, frozenset(),
          (("P1", (False, None)), ("P2", (False, None))), None, False)
    parent, todo, found, n = {s0: None}, deque([s0]), {}, 0
    while todo:
        s = todo.popleft()
        n += 1
        nexts = steps(rule, s)
        part = dict(s[5])
        got = {p: part[p][1] for p in part if part[p][1]}
        bad = []
        if len(set(got.values())) > 1:
            bad.append("A1")
        if C in got.values() and not all(part[p][0] for p in part):
            bad.append("A2")
        if not any(m for _, _, m in nexts) and any(
                lk and not ap for lk, ap in part.values()):
            bad.append("A3")
        for b in bad:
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
    return n, traces
