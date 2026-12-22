"""Fault budgets of one classical instance with crash faults on top.

n >= 3f + 2c + 1, quorum q = n - f - c.
Safety: two quorums meet in 2q - n >= f + 1 members, so they share an honest one.
Liveness: q members are up when at most f Byzantine and c crashed members are silent.
Release at threshold q (L19 rule 4): a coalition of q - 1 = 2f + c learns nothing.
Run: python3 -I instance_params.py
"""

def budgets(n):
    rows = []
    for c in range(0, n):
        f = (n - 1 - 2 * c) // 3
        if f < 0:
            break
        q = n - f - c
        assert 2 * q - n >= f + 1
        rows.append((f, c, q, q - 1, f + c))
    return rows

for n in (4, 7, 10, 31, 100, 1000):
    print(f"n = {n}")
    print("   f    c    q  secrecy(q-1)  silent tolerated (f+c)")
    seen = set()
    for f, c, q, s, t in budgets(n):
        if f in seen:
            continue
        seen.add(f)
        if n > 31 and f % max(1, n // 30) and c not in (0,):
            # print a sparse selection for large n
            if f not in (n // 5, n // 4, (n - 1) // 3):
                continue
        print(f"{f:4d} {c:4d} {q:4d} {s:12d} {t:12d}")
    print()
