"""Late corruption of a retired validator set, on and off.

Three negative results of the atomic-commit work have a retired validator set
that is corrupted after its handover and signs for its past. Each is run here
in the model of confirm.py with this move (`late`) and without it, and with
nothing else changed. Without the move is what key erasure gives: a validator
set signs nothing after its handover.

  1  a certified step before the decision is necessary
  2  an arbiter with two branches after a handover blocks
  3  a forged confirmation leaves a safe participant locked (run M15)

A result that says "no protocol has these properties" fails without the move
if some protocol has them. So 1 and 2 are run for the rules that the result
excludes, `no step` and `convict`, and also for the paper's protocol.
"""
from confirm import run, subsets


def report():
    good = True

    def show(title, want, *a, **kw):
        nonlocal good
        bad, n = run(*a, **kw)
        good &= bad == set(want.split())
        print(f"   {title}: {n} states; violated: "
              f"{', '.join(sorted(bad)) or 'none'}"
              f"{'' if bad == set(want.split()) else '   UNEXPECTED'}",
              flush=True)

    AT, T = "agreement termination", "termination"
    print("  1. No confirmations. The arbiters are unsafe, so the adversary "
          "may break agreement and\n     termination in any case. Validity "
          "of a safe participant is what the step protects.")
    for rule, m in (("evidence", 1), ("no step", 1), ("no step", 2)):
        U = {f"R{i}" for i in range(1, m + 1)}
        show(f"{rule}, m={m}, arbiters unsafe, retired set of P1 corrupted "
             "late", AT + " validity", rule, 2, m, U, (), {"P1"})
        show(f"{rule}, m={m}, the same without late corruption", AT, rule, 2,
             m, U)
    for rule, sizes in (("evidence", ((2, 1), (2, 2), (3, 1))),
                        ("no step", ((2, 1), (2, 2), (3, 1)))):
        for k, m in sizes:
            P = {f"P{i}" for i in range(1, k + 1)}
            R = {f"R{i}" for i in range(1, m + 1)}
            n = states = 0
            worse = []
            for u in subsets(P | R):
                for d in subsets((P | R) - u):
                    if len(u) + len(d) > (4 if k + m < 4 else 2):
                        continue
                    bad, size = run(rule, k, m, u, d)
                    ref, _ = run("carried", k, m, u, d)
                    n, states = n + 1, states + size
                    if bad != ref:
                        worse.append((sorted(u), sorted(d), sorted(bad - ref)))
            good &= bool(worse) == (rule == "evidence" and m == 2)
            print(f"   {rule}, k={k}, m={m}, no late corruption: {n} "
                  f"assignments, {states} states; unlike the protocol with "
                  f"confirmations in {len(worse)} {worse or ''}", flush=True)

    print("  2. One arbiter unsafe, with two branches that both answer, no "
          "late corruption.")
    for who in ("R1", "R2"):
        for relay in (False, True):
            tag = "handovers relayed" if relay else "handovers withheld"
            show(f"carried, m=2, {who} forks, {tag}", T, "carried", 2, 2,
                 {who}, answers="branches", relay=relay)
            # Withheld handovers matter to a safe arbiter after the forked one.
            show(f"convict, m=2, {who} forks, {tag}",
                 T if who == "R1" and not relay else "",
                 "convict", 2, 2, {who}, answers="branches", relay=relay)
    for k, m, who, want, kw in (
            (2, 3, ("R1",), "", {}), (2, 3, ("R2",), "", {}),
            (2, 3, ("R3",), "", {}), (3, 2, ("R1",), "", {}),
            (3, 2, ("R2",), "", {}), (2, 2, ("P1", "R1"), "", {}),
            (2, 2, ("P1", "R2"), "", {}), (2, 3, ("R1", "R2"), "", {}),
            (2, 3, ("R2", "R3"), "", {}), (2, 3, ("R1", "R3"), T, {}),
            (2, 3, ("R1", "R3"), "", {"justified": True}),
            (2, 2, ("R1", "R2"), "agreement", {})):
        show(f"convict, k={k}, m={m}, {', '.join(who)} fork, handovers "
             f"relayed{', every endorsement justified' if kw else ''}", want,
             "convict", k, m, set(who), answers="branches", relay=True, **kw)
    print("     The other arbiter R2 (R1) is safe, and its retired validator "
          "set signs a second branch late:")
    for bad, safe in (("R1", "R2"), ("R2", "R1")):
        for rule, want in (("carried", T), ("convict", AT)):
            show(f"{rule}, m=2, {bad} unsafe, {safe} corrupted late", want,
                 rule, 2, 2, {bad}, (), {safe}, relay=True)
            show(f"{rule}, m=2, {bad} unsafe, the same without late "
                 "corruption", T, rule, 2, 2, {bad}, relay=True)

    print("  3. The protocol, R1 on one chain and P2 unsafe.")
    show("carried, m=2, a confirmation of the safe P1 forged late", T,
         "carried", 2, 2, {"R1", "P2"}, (), {"P1"}, answers="one chain",
         forge="conf")
    show("carried, m=2, the same without late corruption", "", "carried", 2,
         2, {"R1", "P2"}, answers="one chain")
    return good


if __name__ == "__main__":
    print(report())
