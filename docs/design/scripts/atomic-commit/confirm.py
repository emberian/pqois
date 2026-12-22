"""Termination when another participant forks at a handover.

The commit protocol with one change of validator set. An unsafe instance
issues any statement of its own at any time, and a verifier may at any time
record a handover of it whose chain contains any subset of its statements. From
then on this verifier accepts from it only the statements in that subset (the
rule for old statements), and the first handover recorded is kept. The next
validator set of an unsafe instance signs nothing.

Handovers of safe instances are left out: a statement that one verifier
accepted can be shown to every other (`all_can_be_shown` in the Isabelle
development). The exception is `late`: a safe participant hands over, every
verifier records it, and only then the retired validator set is corrupted and
issues a lock that was never made.

Rules:
  receipts   Commit, Endorse and Apply check the lock receipts (Table 1)
  confirm    a participant that has locked checks the lock receipts and
             certifies Confirmed. The first arbiter commits on Confirmed of
             all. Apply needs the participant's own confirmation
  all check  confirm, and the later arbiters check the confirmations too
  word       receipts, but Apply takes the lock on the arbiters' commit
  evidence   receipts, but Apply takes a lock that conflicts with the recorded
             handover if every arbiter certified commit
  give up    receipts, but a participant that sees such a conflict after a
             commit applies fail
"""
from itertools import chain, combinations

C, F = "commit", "fail"
RULES = ("receipts", "confirm", "all check", "word", "evidence", "give up")


def subsets(xs):
    xs = sorted(xs)
    return [frozenset(c) for c in chain.from_iterable(
        combinations(xs, r) for r in range(len(xs) + 1))]


def run(rule, k, m, unsafe=(), dead=(), late=()):
    """(violated properties, number of states)"""
    P = [f"P{i}" for i in range(1, k + 1)]
    R = [f"R{i}" for i in range(1, m + 1)]
    unsafe, dead = frozenset(unsafe), frozenset(dead)
    confirms = rule in ("confirm", "all check")
    own = {**{p: ("lock", "conf") if confirms else ("lock",) for p in P},
           **{r: (C, F) for r in R}}
    safe = [x for x in P + R if x not in unsafe]

    # pool: statements issued. st: per safe instance, "free", "locked",
    # "confirmed", or an outcome. rec: (verifier, unsafe instance) -> subset.
    # gone: safe participants whose retired validator set has been corrupted
    # after every verifier recorded a handover with the given statements.
    def successors(s):
        pool, st, passed, rec, gone = s
        S, K, G = dict(st), dict(rec), dict(gone)

        def acc(v, x, stmt):
            if (x, stmt) not in pool:
                return False
            return (v, x) not in K or stmt in K[v, x]

        def conflict(v, x):
            """A lock receipt of x exists that v's record of x excludes."""
            return ((x, "lock") in pool and (v, x) in K
                    and "lock" not in K[v, x]) or (x, "forged") in pool

        def every(v, stmt):
            return all(acc(v, p, stmt) for p in P)

        def go(must, add=(), who=None, to=None, **new):
            return ((pool | frozenset(add),
                     tuple(sorted({**S, who: to}.items())) if who else st,
                     new.get("passed", passed), new.get("rec", rec),
                     new.get("gone", gone)), must)

        for x in unsafe:
            for stmt in own[x]:
                if (x, stmt) not in pool:
                    yield go(False, [(x, stmt)])
            for v in safe:
                if (v, x) not in K:
                    for sub in subsets(own[x]):
                        yield go(False, rec=tuple(sorted(
                            {**K, (v, x): sub}.items(),
                            key=lambda e: (e[0], sorted(e[1])))))
        for x in late:
            if x in S and x not in G:
                yield go(False, gone=tuple(sorted(
                    {**G, x: S[x] != "free"}.items())))
            elif x in G and not G[x] and (x, "forged") not in pool:
                yield go(False, [(x, "forged")])
        for p in P:
            if p in unsafe:
                continue
            live = p not in dead
            if S[p] == "free":
                yield go(False, [(p, "lock")], p, "locked")
            if S[p] == "locked" and confirms and every(p, "lock"):
                yield go(live, [(p, "conf")], p, "confirmed")
            if S[p] not in ("locked", "confirmed"):
                continue
            for o in (C, F):
                if not all(acc(p, r, o) for r in R):
                    continue
                ok, out = True, o
                if o == C:
                    if confirms:
                        ok = S[p] == "confirmed"
                    elif rule == "word":
                        ok = True
                    elif rule == "evidence":
                        ok = all(acc(p, q, "lock") or conflict(p, q)
                                 for q in P)
                    elif not every(p, "lock"):
                        ok = rule == "give up" and any(
                            conflict(p, q) for q in P)
                        out = F
                if ok:
                    yield go(live, (), p, out)
        for i, r in enumerate(R):
            if r in unsafe:
                continue
            live = r not in dead
            need = "conf" if confirms else "lock"
            if i == 0:
                if not passed:
                    yield go(live, passed=True)
                    if S[r] == "free" and every(r, need):
                        yield go(False, [(r, C)], r, C)
                elif S[r] == "free":
                    yield go(live, [(r, F)], r, F)
                continue
            for o in (C, F):
                if S[r] == "free" and all(acc(r, q, o) for q in R[:i]) and (
                        o == F or rule == "confirm" or every(r, need)):
                    yield go(live, [(r, o)], r, o)

    s0 = (frozenset(), tuple(sorted((x, "free") for x in safe)),
          R[0] in unsafe, (), ())
    seen, todo, bad = {s0}, [s0], set()
    while todo:
        s = todo.pop()
        nexts, S = list(successors(s)), dict(s[1])
        done = {S[p] for p in P if p in S} & {C, F}
        if len(done) == 2:
            bad.add("agreement")
        if C in done and (
                any(S.get(p) == "free" for p in P)
                or any((p, "lock") not in s[0] for p in P)):
            bad.add("validity")
        if not any(must for _, must in nexts) and any(
                S.get(p) in ("locked", "confirmed") and p not in dead
                for p in P):
            bad.add("termination")
        for t, _ in nexts:
            if t not in seen:
                seen.add(t)
                todo.append(t)
    return bad, len(seen)


def report():
    good = True
    for rule in ("receipts", "confirm"):
        for k, m in ((2, 1), (2, 2), (3, 1)):
            P = {f"P{i}" for i in range(1, k + 1)}
            R = {f"R{i}" for i in range(1, m + 1)}
            n = states = miss = 0
            for u in subsets(P | R):
                for d in subsets((P | R) - u):
                    if len(u) + len(d) > (4 if k + m < 4 else 2):
                        continue
                    bad, size = run(rule, k, m, u, d)
                    want = set()
                    if R <= u and len(P - u) > 1:
                        want.add("agreement")
                    if P - u - d and (R & (u | d)
                                      or rule == "receipts" and P & u):
                        want.add("termination")
                    n, states, miss = n + 1, states + size, miss + (bad != want)
            good &= not miss
            print(f"   {rule}, k={k}, m={m}: {n} assignments, {states} "
                  f"states; mismatches {miss}")
    print("   Prediction. Agreement fails iff every arbiter is unsafe and two "
          "participants are safe.\n"
          "     Termination of a live safe participant fails iff an arbiter is "
          "unsafe or dead or,\n"
          "     with the lock receipts checked at Apply, another participant "
          "is unsafe. Validity never fails.")

    def show(title, want, *a, **kw):
        nonlocal good
        bad, n = run(*a, **kw)
        good &= bad == set(want)
        print(f"   {title}: {n} states; violated: "
              f"{', '.join(sorted(bad)) or 'none'}"
              f"{'' if bad == set(want) else '   UNEXPECTED'}")

    show("confirm, later arbiters check the confirmations, P1 unsafe, m=2",
         {"termination"}, "all check", 2, 2, {"P1"})
    show("the arbiters' word replaces the lock receipts, R1 unsafe",
         {"agreement", "validity", "termination"}, "word", 2, 1, {"R1"})
    show("a conflicting lock receipt counts after a commit, P1 unsafe", (),
         "evidence", 2, 1, {"P1"})
    show("the same, R1 unsafe, P1 safe, its retired set corrupted after all "
         "recorded the handover", {"agreement", "validity", "termination"},
         "evidence", 2, 1, {"R1"}, (), {"P1"})
    show("confirm in the same situation", {"agreement", "termination"},
         "confirm", 2, 1, {"R1"}, (), {"P1"})
    show("a participant that sees the conflict gives up, P1 unsafe, k=3",
         {"agreement"}, "give up", 3, 1, {"P1"})
    return good


if __name__ == "__main__":
    print(report())
