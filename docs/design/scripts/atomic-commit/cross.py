"""A second model of the protocol, written apart from model.py.

It differs from model.py where that one abstracts: the first arbiter has
heights; an object may have several holders, and then every statement about it
counts only with a receipt from each, the confirmation included; `exited` is a statement of its own; what
a participant remembers is explicit; freezing is voluntary unless another
participant is seen to be out. With `last`, each participant has a last height
for a record, after which it takes no lock for it and applies no fail to a free
object, unless the other holder of the object shows that it did either.
"""
from collections import deque
from itertools import chain, combinations

C, F = "commit", "fail"


def subsets(xs):
    xs = sorted(xs)
    return [frozenset(c) for r in range(len(xs) + 1)
            for c in combinations(xs, r)]


class Cfg:
    """lanes: name -> (((holders, version), ...), arbiters)"""

    def __init__(self, lanes, unsafe=(), dead=(), exit=False, settled=True,
                 prune=False, index=False, void=True, deadline=1, last=False,
                 other="", keep=True, late_fail=False, foreign=(),
                 signed=True, willing=True, outsider=False):
        self.lanes, self.exit, self.settled = lanes, exit, settled
        self.unsafe, self.dead = frozenset(unsafe), frozenset(dead)
        self.prune, self.index, self.deadline = prune, index, deadline
        self.void = void    # fail may be applied to a free object
        self.last = last
        # An operation outside the lanes: "before" raises a version below the
        # one that the record names; "after" is signed by the owner on the
        # record's own version once no holder can lock for the record.
        self.other = other
        self.keep = keep            # a refusal outlives a version change
        self.late_fail = late_fail  # fail on a free object at any height
        self.foreign = foreign      # (lane, holder): owner has not signed
        self.signed = signed        # the guard of fail checks the signature
        self.willing = willing      # owners named in the record may freeze
        # The object's present owner may freeze as well. Before the version
        # that the record names, that is somebody the record does not name.
        self.outsider = outsider


def counts(certs, holders, *st):
    return all((h,) + st in certs for h in holders)


def locks(c, certs, T):
    return all(counts(certs, hs, "lock", T, v) for hs, v in c.lanes[T][0])


def confirmed(c, certs, T):
    return all(counts(certs, hs, "conf", T) for hs, _ in c.lanes[T][0])


def prefix(c, certs, T, o, n):
    return all((r, "dec", T, o) in certs for r in c.lanes[T][1][:n])


def final(c, certs, T, o):
    return prefix(c, certs, T, o, len(c.lanes[T][1]))


def successors(c, S):
    """[(state, obligatory)]. State: certificates; per safe holder (version,
    lock, frozen, still the seller's, memory, history); arbiters' records;
    heights of the first arbiters."""
    certs, hold, arb, ht = S
    H, A, G, out = dict(hold), dict(arb), dict(ht), []

    def emit(add, must, h=(), a=(), g=()):
        n = (certs | frozenset(add), tuple(sorted({**H, **dict(h)}.items())),
             tuple(sorted({**A, **dict(a)}.items())),
             tuple(sorted({**G, **dict(g)}.items())))
        if n != S:
            out.append((n, must))

    for r in G:
        if G[r] < c.deadline:
            emit((), r not in c.dead, g={r: G[r] + 1})
    for T, (parts, arbs) in c.lanes.items():
        for j, (hs, v) in enumerate(parts):
            others = [q for i, (q, _) in enumerate(parts) if i != j]
            for h in hs:
                if h in c.unsafe:
                    emit([(h, "lock", T, v)], False)
                    emit([(h, "conf", T)], False)
                    if c.exit:
                        emit([(h, "out", T)], False)
                        for o in (C, F):
                            emit([(h, "in", T, o)], False)
                    continue
                ver, lk, frozen, own, mem, hist = H[h]
                live, refused = h not in c.dead, ("refused", T) in mem
                closed = ("closed", T) in mem
                alien = (T, h) in c.foreign
                if c.last and not closed:
                    # From here on a refusal of T has nothing left to stop.
                    emit((), False, h={h: (ver, lk, frozen, own,
                         mem - {("refused", T)} | {("closed", T)}, hist)})
                if c.other == "before" and lk is None and ver < v:
                    kept = mem if c.keep else mem - {("refused", T)}
                    emit((), False,
                         h={h: (ver + 1, None, False, own, kept, hist)})
                if c.other == "after":
                    if all(H[g][0] == v and H[g][1] is None
                           and ("closed", T) in H[g][4]
                           for g in hs if g in H):
                        emit([(h, "owner", v)], False)
                    if lk is None and ver == v and any(
                            (g, "owner", v) in certs for g in hs):
                        emit((), live, h={h: (ver + 1, None, False, own,
                             mem | {("renewed", v)}, hist)})
                if lk is None and ver == v and own and not refused \
                        and not closed and not alien:
                    emit([(h, "lock", T, v)], False,
                         h={h: (ver, T, False, own, mem, hist)})

                ready = ("confirmed", T) in mem
                if lk == T and not ready and locks(c, certs, T):
                    emit([(h, "conf", T)], live, h={h: (ver, lk, frozen, own,
                         mem | {("confirmed", T)}, hist)})

                def leave(o, statement):
                    m = mem - {("confirmed", T)} | {("settled", T)} if c.settled else frozenset()
                    emit([statement], live,
                         h={h: (ver + 1, None, False, own and o != C, m,
                                hist + ((T, o),))})
                if lk == T and not frozen:
                    for o in (C, F):
                        if final(c, certs, T, o) and (o == F or ready):
                            leave(o, (h, "in", T, o))
                if c.void and lk is None and ver == v and own \
                        and not refused \
                        and not (alien and c.signed) \
                        and (not closed or c.late_fail or any(
                            (g, "lock", T, v) in certs
                            or (g, "in", T, F) in certs
                            for g in hs if g != h)) \
                        and final(c, certs, T, F):
                    leave(F, (h, "in", T, F))
                if not c.exit:
                    continue
                shown = any(counts(certs, q, "out", T) for q in others)
                ask = shown or c.willing or c.outsider and ver < v
                if ask and lk == T and not frozen:
                    emit([(h, "out", T)], live and shown,
                         h={h: (ver, lk, True, own, mem, hist)})
                if ask and lk != T and ("settled", T) not in mem \
                        and not refused:
                    emit([(h, "out", T)], live and shown,
                         h={h: (ver, lk, frozen, own, mem | {("refused", T)},
                                hist)})
                if lk == T and frozen:
                    left = [counts(certs, q, "out", T) for q in others]
                    into = [[o for o in (C, F)
                             if counts(certs, q, "in", T, o)
                             and final(c, certs, T, o)] for q in others]
                    if all(left):
                        leave(F, (h, "exited", T, F))
                    if all(a or b for a, b in zip(left, into)):
                        for o in {o for b in into for o in b
                                  if o == F or ready}:
                            leave(o, (h, "exited", T, o))
        for i, r in enumerate(arbs):
            for o in (C, F):
                if i:
                    enabled = prefix(c, certs, T, o, i)
                elif o == C:
                    enabled = G[r] < c.deadline and confirmed(c, certs, T)
                else:
                    enabled = G[r] >= c.deadline
                if r in c.unsafe:
                    said = any((r, "dec", T, x) in certs
                               and prefix(c, certs, T, x, i)
                               and (i or x == F or confirmed(c, certs, T))
                               for x in (C, F))
                    emit([(r, "dec", T, o)],
                         enabled and not said and r not in c.dead)
                    continue
                if c.index and i == 0 and o == C and any(
                        U != T and A.get((r, U)) == C
                        and set(c.lanes[U][0]) & set(parts) for U in c.lanes):
                    enabled = False
                if enabled and (r, T) not in A:
                    emit([(r, "dec", T, o)], r not in c.dead, a={(r, T): o})
            if c.prune and i == 0 and r not in c.unsafe and A.get((r, T)) \
                    and G[r] >= c.deadline:
                kept = tuple((k, x) for k, x in arb if k != (r, T))
                out.append(((certs, hold, kept, ht), False))
    return out


def contradictory(certs):
    """Instances with two statements that no valid chain contains."""
    bad = set()
    for x in certs:
        if x[1] == "dec" and (x[0], "dec", x[2], F if x[3] == C else C) in certs:
            bad.add(x[0])
        if x[1] == "out" and any((x[0], "in", x[2], o) in certs
                                 for o in (C, F)):
            bad.add(x[0])
        if x[1] == "lock" and any(
                y[0] == x[0] and y[1] == "lock" and y[3] == x[3]
                and y[2] != x[2] for y in certs):
            bad.add(x[0])
    return bad


def run(c):
    """(violations, contradictory instances per A1 state, states)"""
    holders = {h for parts, _ in c.lanes.values() for hs, _ in parts
               for h in hs} - c.unsafe
    s0 = (frozenset(),
          tuple((h, (0, None, False, True, frozenset(), ()))
                for h in sorted(holders)), (),
          tuple(sorted((r, 0) for r in {v[1][0] for v in c.lanes.values()})))
    seen, todo, bad, evidence = {s0}, deque([s0]), set(), []
    while todo:
        s = todo.popleft()
        nexts, H = successors(c, s), dict(s[1])
        quiet = not any(m for _, m in nexts)
        guilty, sold = contradictory(s[0]), {}
        if guilty - c.unsafe:
            bad.add("FRAMED")
        if not c.willing and any(x[1] == "out" for x in s[0]):
            bad.add("FORCED OUT")
        for T, (parts, _) in c.lanes.items():
            res = set()
            for hs, v in parts:
                safe = [h for h in hs if h in H]
                for h in safe:
                    mine = [o for t, o in H[h][5] if t == T]
                    res |= set(mine)
                    if len(mine) > 1:
                        bad.add("TWICE")
                    if quiet and H[h][1] == T and h not in c.dead:
                        bad.add("A3")
                if quiet and len({(H[h][0], ("renewed", v) in H[h][4])
                                  for h in safe}) > 1:
                    bad.add("HALVES APART")
                if any((h, "owner", v) in s[0] for h in hs) and any(
                        H[h][0] > v and ("renewed", v) not in H[h][4]
                        for h in safe):
                    bad.add("CANCELLED")
                if any((T, h) in c.foreign and any(t == T for t, _ in H[h][5])
                       for h in safe):
                    bad.add("STRANGER")
            if len(res) > 1:
                bad.add("A1")
                evidence.append(guilty)
            if C in res and not locks(c, s[0], T):
                bad.add("A2")
            if any((T, C) in H[h][5] for hs, _ in parts[1:] for h in hs
                   if h in H):
                sold.setdefault(parts[0][0][0], []).append(T)
        if any(len(x) > 1 for x in sold.values()):
            bad.add("SOLD TWICE")
        for t, _ in nexts:
            if t not in seen:
                seen.add(t)
                todo.append(t)
    return bad, evidence, len(seen)


def lane(k, m):
    return {"T": (tuple(((f"P{i}",), 0) for i in range(1, k + 1)),
                  tuple(f"R{i}" for i in range(1, m + 1)))}


def two_lanes(holders, version, second):
    return {"T": (((holders, 0), (("P2",), 0)), ("R1",)),
            "U": (((holders, version), (("P3",), 0)), (second,))}


def report():
    good = True

    def names(bad):
        return ", ".join(sorted(bad)) or "none"

    def show(title, cfg, want):
        nonlocal good
        bad, _, n = run(cfg)
        good &= bad == set(want)
        print(f"   {title}: {n} states; violated: {names(bad)}"
              f"{'' if bad == set(want) else '   UNEXPECTED'}")

    for exit in (False, True):
        for k, m in ((2, 1), (2, 2), (3, 1), (3, 2)):
            L = lane(k, m)
            P = {f"P{i}" for i in range(1, k + 1)}
            R = set(L["T"][1])
            n = states = miss = bare = 0
            for u in subsets(P | R):
                for d in subsets(P | R):
                    if exit and u and d:
                        continue
                    bad, ev, size = run(Cfg(L, u, d, exit=exit))
                    n, states = n + 1, states + size
                    want = set()
                    if len(P - u) > 1 and (R <= u or exit and k > 2 and P & u):
                        want.add("A1")
                    if not exit and P - u - d and (
                            R & d or m > 1 and "R1" in u):
                        want.add("A3")
                    if exit and not u and d and P - d:
                        want.add("A3")
                    if exit and u:          # termination not predicted here
                        bad.discard("A3")
                    miss += bad != want
                    bare += any(not (R <= e or exit and e & P) for e in ev)
            good &= not (miss or bare)
            print(f"   {'exit' if exit else 'chain'}, k={k}, m={m}: "
                  f"{n} assignments, {states} states; mismatches {miss}; "
                  f"A1 without evidence {bare}")
    print("   Prediction. Chain: A1 fails iff every arbiter is unsafe and two "
          "participants are safe,\n"
          "     A3 iff an arbiter is dead, or the first of several is unsafe. "
          "Exit: A1 fails iff two "
          "participants are safe and every arbiter\n"
          "     is unsafe, or k = 3 and a participant is; with all safe and "
          "nobody obliged to begin the\n"
          "     exit, A3 fails iff anyone is dead. Every A1 state has a "
          "contradictory pair for every\n"
          "     arbiter or, with the exit, for a participant.")
    two = lane(2, 1)
    show("exit, a participant forgets which lanes it settled, all safe",
         Cfg(two, exit=True, settled=False), {"A1", "FRAMED"})
    for m, want in ((1, {"A1", "FRAMED"}), (2, {"FRAMED"})):
        show(f"the first of {m} arbiters forgets a settled lane, all safe",
             Cfg(lane(2, m), prune=True), want)
    show("exit, k=3, P2 unsafe, P3 dead, arbiter safe and live",
         Cfg(lane(3, 1), {"P2"}, {"P3"}, exit=True), {"A1", "A3"})
    show("the same without the exit",
         Cfg(lane(3, 1), {"P2"}, {"P3"}), ())
    pair = {"T": (((("I", "E"), 0), (("P2",), 0)), ("R1",))}
    show("jointly held object, fail applied only to a locked one, all safe",
         Cfg(pair, void=False), {"HALVES APART"})
    show("jointly held object, all safe", Cfg(pair), ())
    n = states = miss = 0
    for u in subsets({"I", "E", "P2", "R1"}):
        for d in subsets({"I", "E", "P2", "R1"}):
            bad, _, size = run(Cfg(pair, u, d))
            left = {"I", "E", "P2"} - u
            want = {"A1"} if len(left) > 1 and "R1" in u else set()
            if "R1" in d and left - d:
                want.add("A3")
            if {"I", "E"} <= left and {"I", "E"} & d:
                want.add("HALVES APART")
            n, states, miss = n + 1, states + size, miss + (bad != want)
    good &= not miss
    print(f"   jointly held object, every unsafe and dead set: {n} "
          f"assignments, {states} states; mismatches {miss}")
    show("jointly held object with the exit, all safe and live",
         Cfg(pair, exit=True), {"A1", "A3", "HALVES APART"})
    miss = n = states = 0
    for k, m in ((2, 1), (2, 2)):
        L = lane(k, m)
        P, R = {"P1", "P2"}, set(L["T"][1])
        for u in subsets(P | R):
            for d in subsets(P | R):
                bad, _, size = run(Cfg(L, u, d, last=True))
                want = {"A1"} if not P & u and R <= u else set()
                if P - u - d and (R & d or m > 1 and "R1" in u):
                    want.add("A3")
                n, states, miss = n + 1, states + size, miss + (bad != want)
    good &= not miss
    print(f"   chain with last heights, k=2, m=1, 2: {n} assignments, "
          f"{states} states; mismatches {miss}")
    show("exit with last heights, all safe",
         Cfg(two, exit=True, last=True), ())
    ahead = {"T": (((("P1",), 0), (("P2",), 1)), ("R1",))}
    show("exit, P2's object one version early, refusals dropped when the "
         "version changes, all safe",
         Cfg(ahead, exit=True, last=True, other="before", keep=False),
         {"A1", "FRAMED"})
    show("the same, a refusal kept until the last height",
         Cfg(ahead, exit=True, last=True, other="before"), ())
    show("a record that the owner of P2's object did not sign, fail does not "
         "check", Cfg(two, foreign=(("T", "P2"),), signed=False),
         {"STRANGER"})
    show("the same, every guard checks",
         Cfg(two, foreign=(("T", "P2"),)), ())
    show("one holder, the owner reuses the version after the last height, "
         "fail at any height",
         Cfg(two, last=True, other="after", late_fail=True), {"CANCELLED"})
    show("the same, no fail on a free object after the last height",
         Cfg(two, last=True, other="after"), ())
    show("two holders, the owner reuses the version after both last heights, "
         "fail at any height",
         Cfg(pair, last=True, other="after", late_fail=True),
         {"CANCELLED", "HALVES APART"})
    show("the same, fail after the last height only if the other holder acted",
         Cfg(pair, last=True, other="after"), ())
    show("the same, the first holder unsafe",
         Cfg(pair, {"I"}, last=True, other="after"), {"CANCELLED"})
    show("exit, P2's object one version early, no owner in the record wants "
         "to leave, the present owner may freeze",
         Cfg(ahead, exit=True, last=True, other="before", willing=False,
             outsider=True), {"FORCED OUT"})
    show("the same, only the owner that the record names may",
         Cfg(ahead, exit=True, last=True, other="before", willing=False), ())
    print("   One object in two lanes; the unsafe sets for which both commit:")
    for text, second in (("arbiters R1, R2", "R2"),
                         ("R1 in both lanes, one commit per version", "R1")):
        for holders in (("I",), ("I", "E")):
            for version in (0, 1):
                L, hits, miss = two_lanes(holders, version, second), [], 0
                sizes = {}
                for u in subsets(set(holders) | {"R1", second}):
                    bad, _, n = run(Cfg(L, u, index=second == "R1"))
                    sizes["+".join(sorted(u))] = n
                    want = set(holders) <= u and (
                        second == "R2" or version == 1 or "R1" in u)
                    if version == 1 and "R1" in u:
                        want = True
                    miss += ("SOLD TWICE" in bad) != want
                    if "SOLD TWICE" in bad:
                        hits.append("+".join(sorted(u)))
                good &= not miss
                print(f"     {text}; held by {'+'.join(holders)}; second "
                      f"version {version}: {', '.join(hits)}\n"
                      f"       {len(sizes)} assignments, "
                      f"{sum(sizes.values())} states; with only I unsafe "
                      f"{sizes['I']}")
    return good


if __name__ == "__main__":
    print(report())
