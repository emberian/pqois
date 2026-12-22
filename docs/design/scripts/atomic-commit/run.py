"""Run every configuration and write the results.

Usage: python3 -I run.py > run.out
"""
import sys
import time
from itertools import chain, combinations
from pathlib import Path

# Isolated mode leaves the script's own directory off the path.
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))

import combined
import confirm
import cross
import dictionary
import evidence
import follow
import roster
import signers
import tradeoff
import views
import whole
from model import Config, Lane, explore


def subsets(xs):
    return chain.from_iterable(combinations(xs, r) for r in range(len(xs) + 1))


def swap(k, m, own=False):
    """`own`: the first m participants are the arbiters, in order."""
    parts = tuple(f"P{i + 1}" for i in range(k))
    arbs = parts[:m] if own else tuple(f"R{i + 1}" for i in range(m))
    return Lane("T", parts, arbs, (0,) * k)


def show(title, cfg, expect):
    """`expect`: the exact set of violated properties."""
    r = explore(cfg)
    ok = set(r.violated) == set(expect)
    print(f"\n{title}\n  states {r.states}, longest shortest path {r.depth}; "
          f"violated: {', '.join(sorted(r.violated)) or 'none'}"
          f"{'' if ok else '   UNEXPECTED, wanted ' + str(expect)}")
    for name, tr in sorted(r.violated.items()):
        print(f"  {name}:")
        for i, step in enumerate(tr, 1):
            print(f"    {i}. {step}")
    return ok


def sweep(k, m, own=False, thin=False, **kw):
    """Every assignment of unsafe and dead sets. `thin`: every unsafe set with
    nobody dead, and every dead set with nobody unsafe. The dead set changes
    which steps are owed and not which states are reachable, so the thin
    sweep loses nothing for the properties checked in every state."""
    lane = swap(k, m, own)
    names = tuple(dict.fromkeys(lane.parts + lane.arbs)) + (
        ("X",) if kw.get("escape") == "X" else ())
    n = states = big = 0
    table = {}
    for u in subsets(names):
        for d in subsets(names):
            if thin and u and d:
                continue
            r = explore(Config((lane,), frozenset(u), frozenset(d), **kw))
            n, states, big = n + 1, states + r.states, max(big, r.states)
            table[frozenset(u), frozenset(d)] = r
    return lane, n, states, big, table


def main():
    t0 = time.time()
    good = True
    print("1. The protocol: every safe/unsafe and live/dead assignment\n"
          "   k participants, m arbiters in a chain, one lane, complete "
          "state spaces")
    for k, m, own in ((2, 1, 0), (2, 2, 0), (2, 3, 0), (3, 1, 0), (3, 2, 0),
                      (3, 3, 0), (2, 1, 1), (2, 2, 1), (3, 1, 1), (3, 2, 1),
                      (3, 3, 1)):
        lane, n, states, big, table = sweep(k, m, bool(own))
        wrong = 0
        for (u, d), r in table.items():
            safe = [p for p in lane.parts if p not in u]
            want = set()
            if len(safe) > 1 and set(lane.arbs) <= u:
                want.add("A1")
            if any(p not in d for p in safe) and (
                    set(lane.arbs) & d or m > 1 and lane.arbs[0] in u):
                want.add("A3")
            wrong += set(r.violated) != want
            wrong += any(c != set(lane.arbs) for c in r.convicted)
        good &= not wrong
        broken = sum("A1" in r.violated for r in table.values())
        print(f"   k={k} m={m}{' arbiters = first participants' * own}: "
              f"{n} assignments, {states} states (largest {big}); "
              f"A1 fails in {broken}; mismatches with the prediction: {wrong}")
    print("   Prediction, exact in both directions:\n"
          "     A1 fails  iff every arbiter is unsafe (and two participants "
          "are safe)\n"
          "     A3 fails  iff some arbiter is dead, or the first of several "
          "is unsafe (and a\n"
          "               live safe participant exists). An unsafe first "
          "arbiter can certify commit\n"
          "               without the confirmations; the later ones do not "
          "notice, and record it\n"
          "     A2, apply-once, no honest instance convicted: never fail\n"
          "     in every state where A1 fails, the certificates convict "
          "every arbiter")

    print("\n2. A4, everyone safe, live and willing, deadline after the rest")
    for k, m in ((2, 1), (2, 2), (2, 3), (3, 1), (3, 2)):
        r = explore(Config((swap(k, m),), a4=True))
        one = r.finals == {tuple((p, (("T", "commit"),))
                                 for p in swap(k, m).parts)}
        good &= one and not r.violated
        print(f"   k={k} m={m}: {r.states} states, only final outcome is "
              f"commit everywhere: {one}")

    print("\n3. The cooperative exit (freeze)")
    for mode, m in (("vector", 1), ("X", 1), ("vector", 2)):
        for k in (2, 3):
            thin = m > 1 or (mode == "X" and k == 3)
            lane, n, states, _, table = sweep(k, m, thin=thin, escape=mode)
            framed, bare = 0, 0
            for (u, d), r in table.items():
                framed += "FRAMED" in r.violated
                bare += "NO-EVIDENCE" in r.violated
            ps = set(lane.parts)
            # Exact prediction.
            miss = 0
            for (u, d), r in table.items():
                two = len(ps - u) > 1
                allbad = set(lane.arbs) <= u
                if mode == "vector":
                    want = two and (allbad or bool(u & ps) and k > 2)
                else:
                    want = two and (allbad or "X" in u and
                                    bool(u & ps) and k > 2)
                miss += ("A1" in r.violated) != want
                if not u:
                    others = any(ps - d - {p} != ps - {p} for p in ps - d)
                    stuck = bool(ps - d) and (
                        others or mode == "X" and "X" in d)
                    miss += ("A3" in r.violated) != stuck
            good &= not (miss or framed or bare)
            print(f"   {mode}, k={k}, m={m}: {n} assignments, {states} states; "
                  f"mismatches {miss}; honest convicted {framed}; "
                  f"A1 broken without evidence {bare}")
    print("   Prediction, exact: A1 fails iff every arbiter is unsafe, or k = 3 "
          "and a participant is\n"
          "     unsafe (vector), or k = 3 and a participant and X are both "
          "unsafe (X); two\n"
          "     participants being safe. With all instances safe, A3 fails "
          "iff a participant\n"
          "     is dead, or X is; dead arbiters alone no longer block.")
    R1, two, three = frozenset({"R1"}), swap(2, 1), swap(3, 1)
    good &= show("3a. Exit by vector with one unsafe participant of three",
                 Config((three,), frozenset({"P2"}), escape="vector"),
                 {"A1", "A3"})
    good &= show("3b. Exit without the refusal, every instance safe and live",
                 Config((two,), escape="vector", refusal=False), {"A3"})
    good &= show("3c. Exit with the refusal, same",
                 Config((two,), escape="vector"), ())

    print("\n4. Counterexamples: an assumption removed")
    good &= show("4a. The single arbiter is unsafe",
                 Config((two,), R1), {"A1"})
    good &= show("4b. The arbiter is dead", Config((two,), dead=R1), {"A3"})
    both = (Lane("T", ("P1", "P2"), ("R1",), (0, 0)),
            Lane("U", ("P1", "P3"), ("R2",), (0, 0)))
    good &= show("4c. Unsafe participant P1 locks one object in two lanes",
                 Config(both, frozenset({"P1"})), {"DOUBLE-SALE"})
    good &= show("4d. As 4c, locks co-signed by a safe endorser E",
                 Config(both, frozenset({"P1"}), endorser=(("P1", "E"),)), ())
    good &= show("4e. As 4d, E unsafe too",
                 Config(both, frozenset({"P1", "E"}),
                        endorser=(("P1", "E"),)), {"DOUBLE-SALE"})
    same = (both[0], Lane("U", ("P1", "P3"), ("R1",), (0, 0)))
    good &= show("4f. As 4c with one safe arbiter for both lanes, which "
                 "commits an object version once",
                 Config(same, frozenset({"P1"}), index=True), ())
    good &= show("4g. As 4f without that rule",
                 Config(same, frozenset({"P1"})), {"DOUBLE-SALE"})
    good &= show("4h. Two lanes compete for a safe P1's object",
                 Config(both), ())
    later = (both[0], Lane("U", ("P1", "P3"), ("R2",), (1, 0)))
    resale = dict(endorser=(("P1", "E"),), owned=True, max_version=2)
    good &= show("4i. Unsafe P1 sells in T, then locks the next version in U; "
                 "safe E co-signs locks only",
                 Config(later, frozenset({"P1"}), **resale),
                 {"DOUBLE-SALE", "NO-EVIDENCE"})
    good &= show("4j. As 4i, E follows the object: locks and outcomes in order",
                 Config(later, frozenset({"P1"}), witness=True, **resale), ())
    good &= show("4k. As 4j, E unsafe too",
                 Config(later, frozenset({"P1", "E"}), witness=True, **resale),
                 {"DOUBLE-SALE", "NO-EVIDENCE"})
    good &= show("4l. As 4j, E safe, the arbiter of T unsafe",
                 Config(later, frozenset({"P1", "R1"}), witness=True,
                        **resale), {"DOUBLE-SALE"})
    good &= show("4m. As 4j with every instance safe: both lanes can still "
                 "finish", Config(later, witness=True, **resale), ())

    print("\n5. Counterexamples: a rule removed, every instance safe and live "
          "unless named")
    good &= show("5a. Participants may unlock on their own timeout",
                 Config((two,), lock_timeout=True), {"A1", "NO-EVIDENCE"})
    good &= show("5b. Two arbiters decide independently, both must agree",
                 Config((swap(2, 2),), unordered=True), {"A3"})
    good &= show("5c. Three independent arbiters, any two suffice, R3 dead",
                 Config((swap(2, 3),), dead=frozenset({"R3"}),
                        unordered=True, quorum=2), {"A3"})
    good &= show("5d. Three independent arbiters, any two suffice, R3 unsafe",
                 Config((swap(2, 3),), frozenset({"R3"}),
                        unordered=True, quorum=2), {"A1"})
    good &= show("5e. Only the last arbiter's certificate is checked, R2 "
                 "unsafe", Config((swap(2, 2),), frozenset({"R2"}),
                                  last_only=True), {"A1"})
    good &= show("5f. Commit accepted without the lock receipts, R1 unsafe",
                 Config((two,), R1, no_receipts=True), {"A1", "A2"})
    good &= show("5g. The arbiter forgets a settled lane",
                 Config((two,), forget=True), {"A1", "FRAMED"})
    good &= show("5h. The arbiter stops answering for an old lane",
                 Config((two,), refuse_old=True), {"A3"})
    good &= show("5i. As 5h, participants stop taking the lock at a height of "
                 "their own chain",
                 Config((two,), refuse_old=True, lock_by=True), {"A3"})
    good &= show("5j. As 5i, the arbiter always answers",
                 Config((two,), lock_by=True), ())
    good &= show("5k. With the exit, participants forget which lanes they "
                 "settled", Config((two,), escape="vector", lose_settled=True),
                 {"A1", "FRAMED"})

    print("\n6. Replay across steps")
    good &= show("6a. Record omits object versions; the object locks again",
                 Config((two,), unversioned=True, max_version=2), {"ONCE"})
    good &= show("6b. With versions, same bound",
                 Config((two,), max_version=2), ())
    good &= show("6c. P2 only creates an output and does not lock",
                 Config((two,), output_only=frozenset({"P2"})), {"ONCE"})

    print("\n7. Payload sealed to the outcome, two arbiters; P1 pays the "
          "sealer")
    R2 = frozenset({"R2"})
    good &= show("7a. Each arbiter releases after its own decision, R2 unsafe",
                 Config((swap(2, 2),), R2, seal="own"), {"SEAL-EARLY"})
    good &= show("7b. Each releases after the whole chain's certificate, R2 "
                 "unsafe", Config((swap(2, 2),), R2, seal="final"), ())
    good &= show("7c. Single unsafe arbiter",
                 Config((two,), R1, seal="final"),
                 {"A1", "SEAL-EARLY", "SEAL-LOST"})
    good &= show("7d. Sealed to the arbiter, with the exit, everyone safe",
                 Config((two,), escape="vector", seal="final"), {"SEAL-LOST"})
    good &= show("7e. Sealed to P1's own apply, with the exit, everyone safe",
                 Config((two,), escape="vector", seal="apply"), ())
    good &= show("7f. Sealed to P1's own apply, R1 unsafe",
                 Config((two,), R1, seal="apply"), {"A1"})

    print("\n8. A roster change of P1 or of the arbiter in the middle of a "
          "lane")
    print("   (a) a statement of epoch 1 stays acceptable under the closing "
          "digest of epoch 1")
    print("   (b) as (a), P1 may stop for good after its hand-off")
    print("   (c) as (a), the arbiter may stop for good after its hand-off")
    print("   (d) as (c), but a statement of epoch 1 must be certified again "
          "by roster 2")
    print("   (e) as (d), P1 may stop and not the arbiter")
    print("   A3: R never decided. BLOCKED: R decided and a live participant "
          "stays locked")
    for tag, closing, stop in (("a", True, None), ("b", True, "P1"),
                               ("c", True, "R"), ("d", False, "R"),
                               ("e", False, "P1")):
        late = {"A3"} if stop == "R" else set()
        blocked = set() if closing or stop != "R" else {"BLOCKED"}
        for rule, want in (("none", {"A1", "A2"} | late),
                           ("track", {"A1", "A2"} | late | blocked),
                           ("fence", late | blocked),
                           ("window", late | blocked)):
            n, traces = roster.explore(rule, closing, stop)
            good &= set(traces) == want
            print(f"   ({tag}) rule {rule}: {n} states; violated: "
                  f"{', '.join(sorted(traces)) or 'none'}")
            if tag in "bce" or tag == "d" and rule != "fence":
                continue
            for name, tr in sorted(traces.items()):
                print(f"   {name}:")
                for i, step in enumerate(tr, 1):
                    print(f"    {i}. {step}")
    print("   Several hand-offs; verifiers and members of later rosters start "
          "from true anchors")
    for epochs in (3, 4):
        for protect, bind in (("verifiers", False), ("next", False),
                              ("later", False), ("verifiers", True)):
            n, traces = roster.joiners(epochs, protect, bind)
            want = set() if bind or protect == "later" else {"TWO CHAINS"}
            good &= set(traces) == want
            print(f"   {epochs} epochs, protect {protect}"
                  f"{', closing digest in the signed bytes' * bind}: {n} "
                  f"states; violated: {', '.join(sorted(traces)) or 'none'}")
            if epochs == 3 and protect == "next":
                for i, step in enumerate(traces["TWO CHAINS"], 1):
                    print(f"    {i}. {step}")

    print("\n9. Signers convicted by two contradictory certificates")
    for n, f, c, k1, k2 in ((4, 1, 0, 3, 3), (4, 1, 0, 3, 4), (6, 1, 1, 4, 4),
                            (6, 1, 1, 4, 5), (7, 2, 0, 5, 5)):
        res = signers.check(n, k1, k2)
        need = k1 + k2 - n
        ok = all(p == (b >= need) and (not p or few >= need) and not fr
                 for b, (p, few, fr) in res.items())
        good &= ok and need >= f + 1
        print(f"   n={n} f={f} c={c} k={k1},{k2}: a pair exists iff at least "
              f"{need} are Byzantine, convicts at least {need}, never an "
              f"honest member: {ok}")
    res = signers.check(4, 2, 2)
    print(f"   n=4 with certificates of only f+1=2: fewest convicted by a "
          f"pair, by Byzantine count: { {b: r[1] for b, r in res.items()} }")
    res = signers.check(4, 3, 3, lost=1)
    print(f"   n=4 k=3, one honest member restored an old record: honest "
          f"member convictable at b=1: {res[1][2]}")
    print("   Most pairwise contradictory certificates, by Byzantine count b "
          "(- for no limit):")
    for n, k in ((4, 3), (5, 4), (7, 5), (8, 6), (10, 7)):
        row = {b: signers.most(n, k, b) for b in range(2 * k - n, n + 1)}
        good &= all(x == ((n - b) // (k - b) if b < k else None)
                    for b, x in row.items())
        print(f"   n={n} k={k}: " + ", ".join(
            f"b={b}: {x or '-'}" for b, x in row.items()))

    print("\n10. The second model")
    good &= cross.report()

    print("\n11. The liveness trade-off")
    good &= tradeoff.report()

    print("\n12. Termination of the view protocol for m = 3, 4, 5")
    good &= views.report()

    print("\n13. False anchors, rosters of different sizes, evidence across a "
          "hand-off")
    good &= follow.report()

    print("\n14. Dictionaries under an inherited root")
    good &= dictionary.report()

    print("\n15. False anchors, late corruption, late joiners and second "
          "hand-offs together")
    good &= combined.report()

    print("\n16. Evidence when two rosters certified the two outcomes")
    good &= evidence.report()

    print("\n17. Whole runs of the view protocol, every schedule")
    good &= whole.report()

    print("\n18. Termination when another participant forks at a handover")
    good &= confirm.report()

    print(f"\nall as predicted: {good}")
    print(f"{time.time() - t0:.0f} s", file=sys.stderr)
    return not good


if __name__ == "__main__":
    sys.exit(main())
