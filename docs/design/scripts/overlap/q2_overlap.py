"""Q2: participants seated in several committees. python3 -I q2_overlap.py
Baseline (committees.md): one assembly of 171 seats at quorum 0.8 (bad when >= 103 seats corrupt),
pool one-third corrupt, 2^-40."""
import os, sys, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from math import log2, ceil, sqrt, log, exp, comb
from tails import lg_ge, lg_le, p_ge, p_le, kl, H, lg_c, fmt

C, CUT = 171, 103
print("== A. Do two assemblies overlap? Expected common members c^2/n, and the size needed for")
print("   an intersection-based (quorum-system) guarantee: at least one honest common member, 2^-40")
print("        n   | E[common], c=171 | P[some honest common member] | c for honest overlap 2^-40 (phi=1/3 / 1/2) | strict masking, b = n/10: sqrt((2b+1)n)")
for n in (10**3, 10**4, 10**5, 10**6):
    e = C * C / n
    ph = 1 - (1 - (2/3) * C / n) ** C
    need = [ceil(sqrt(40 * log(2) * n / (1 - phi))) for phi in (1/3, 1/2)]
    need = [min(n, x) for x in need]
    b = n // 10
    print(f"   {n:8d} |     {e:8.3f}     |          {ph:.4f}              |        {need[0]:6d} / {need[1]:6d}              |     {ceil(sqrt((2*b+1)*n)):8d}")

print()
print("== B. Several seats of ONE assembly in one failure domain (operator, model family, host)")
print("   171 seats, quorum 0.8, phi = 1/3; domains of g seats fail or collude together")
print("     g  | effective draws | lg P[>=103 corrupt seats] | P[stall] at domain-silent share 5% / 10% / 15%")
for g in (1, 2, 3, 5, 10, 19):
    d = C // g
    cut = ceil(CUT / g)
    st = [p_ge(d, (C - 137) // g + 1, a) for a in (0.05, 0.10, 0.15)]
    print(f"   {g:4d} |     {d:5d}       |        {lg_ge(d, cut, 1/3):8.1f}          |   " + " / ".join(f"{x:.4f}" for x in st))

print()
print("== C. An adversary who sees the whole seating before choosing whom to corrupt (static afterwards)")
print("   Every member holds k seats; K = n*k/c committees; a committee is captured at tau*c corrupt seats.")
print("   Bounds on the captured FRACTION of committees:")
print("     counting:   phi/tau (any seating; attained when k = 1)")
print("     pairs:      (phi/tau)^2 * n/(c*k)   (no two members share two committees: linear spaces, planes)")
print("     sampler:    smallest d with  log2 C(n,phi n) + log2 C(K,dK) + dK*log2 p_bad <= -10  (random seating)")
def sampler_delta(n, c, k, phi, tau):
    K = n * k // c
    lp = lg_ge(c, ceil(tau * c), phi)
    base = lg_c(n, int(phi * n))
    lo, hi = 0, K
    # smallest m such that base + lg_c(K, m') + m'*lp <= -10 for all m' >= m (function decreasing past its peak)
    def ok(m):
        return base + lg_c(K, m) + m * lp <= -10
    m = K
    # scan down from K while ok
    step = max(1, K // 2000)
    last = None
    for mm in range(K, -1, -step):
        if ok(mm):
            last = mm
        else:
            break
    return (last if last is not None else K) / K, lp
for (c, tau, phi) in ((171, 103/171, 1/3), (171, 103/171, 0.25), (100, 1/3, 0.20), (300, 1/3, 0.20)):
    print(f"   c={c}, tau={tau:.3f}, phi={phi:.3f}: counting {min(1, phi/tau):.3f};  D(tau||phi)={kl(tau, phi):.4f} bits/seat; H(phi)={H(phi):.3f}")
    for n in (10**4, 10**6):
        line = f"      n={n:8d}  k:"
        for k in (1, 4, 16, 43, 64, 128, 256):
            if n * k // c < 1:
                continue
            d, lp = sampler_delta(n, c, k, phi, tau)
            pr = (phi / tau) ** 2 * n / (c * k)
            line += f"  {k}: {min(d, phi/tau):.3f}"
        print(line + "   (sampler bound, capped by counting)")
print("   two-layer rule 'a majority of committees must be captured': holds against this adversary when the bound < 1/2")

print()
print("== D. Greedy assignment-aware attack, simulated (a lower bound on what the adversary can do)")
random.seed(20261221)
def greedy(comms, n, budget, need, beta=0.6):
    """comms: list of member lists. potential greedy: corrupt the member with the largest gain."""
    memb = [[] for _ in range(n)]
    for ci, ms in enumerate(comms):
        for m in ms:
            memb[m].append(ci)
    cnt = [0] * len(comms)
    w = [exp(beta * x) for x in range(need + 2)]
    corrupt = set()
    # gain of corrupting m = sum over its committees (not yet captured) of w[x+1]-w[x]
    for _ in range(budget):
        best, bg = None, -1.0
        for m in range(n):
            if m in corrupt:
                continue
            g = 0.0
            for ci in memb[m]:
                x = cnt[ci]
                if x < need:
                    g += w[x + 1] - w[x]
            if g > bg:
                best, bg = m, g
        if best is None:
            break
        corrupt.add(best)
        for ci in memb[best]:
            cnt[ci] += 1
    return sum(1 for x in cnt if x >= need) / len(comms)
def kfold(n, c, k):
    comms = []
    for _ in range(k):
        perm = list(range(n)); random.shuffle(perm)
        comms += [perm[i:i + c] for i in range(0, n, c)]
    return comms
n, c, need, phi = 1200, 30, 18, 1/3
print(f"   random k-fold seating: n={n}, c={c}, captured at {need} of {c} (tau 0.6), budget {int(phi*n)} members; binomial P[a given committee bad] = 2^{lg_ge(c, need, phi):.1f}")
print("     k | committees | greedy captures | counting bound | pair bound")
for k in (1, 2, 4, 8, 16):
    comms = kfold(n, c, k)
    f = greedy(comms, n, int(phi * n), need)
    pair = comb(int(phi * n), 2) / comb(need, 2) / len(comms)
    print(f"   {k:4d} |   {len(comms):5d}    |     {f:.3f}       |     {min(1, phi/0.6):.3f}      |  {min(1.0, pair):.3f} (valid only if no pair is co-seated twice)")
# projective plane PG(2,q)
def plane(q):
    pts = []
    for a in range(q):
        for b in range(q):
            pts.append((1, a, b))
    for b in range(q):
        pts.append((0, 1, b))
    pts.append((0, 0, 1))
    lines = []
    for L in pts:
        lines.append([i for i, P in enumerate(pts) if (L[0]*P[0] + L[1]*P[1] + L[2]*P[2]) % q == 0])
    return len(pts), lines
for q in (23, 31):
    npts, lines = plane(q)
    c = q + 1
    need = ceil(0.6 * c)
    budget = npts // 3
    f = greedy(lines, npts, budget, need)
    pair = comb(budget, 2) / comb(need, 2) / len(lines)
    fl = budget // c  # whole lines the budget covers, ignoring overlaps
    print(f"   projective plane q={q}: n={npts} members and {len(lines)} committees of {c}, every member in {c}, any two committees share exactly 1")
    print(f"      captured at {need} of {c}; budget {budget}: greedy captures {f:.3f}; pair bound {pair:.3f}; counting bound 0.556; 'fill whole lines' captures about {fl/len(lines):.3f}")
    print(f"      binomial P[a given line bad] under random corruption = 2^{lg_ge(c, need, 1/3):.1f}")

print()
print("== E. Members seated in several of K consecutive assemblies (the bribery cut counted in members)")
print("   K assemblies of 171; depth-K acceptance needs 103 seats in each: 103*K seats.")
print("        n   |  K | seats | E[distinct members] | E[members holding >= 2 of these seats] | cut in members if multi-seat holders are bought first (approx)")
for n in (10**3, 10**4, 10**5):
    for K in (2, 4, 8):
        S = K * C
        lam = S / n
        distinct = n * (1 - exp(-lam))
        multi = n * (1 - exp(-lam) - lam * exp(-lam))
        # buying a member with j seats yields j*(103/171) useful seats on average across the K assemblies
        mean_mult = S / distinct
        cut = CUT * K / mean_mult
        print(f"   {n:8d} | {K:2d} | {S:5d} |      {distinct:8.0f}       |            {multi:8.0f}                |   {cut:6.0f} of {CUT*K}")

print()
print("== F. Sampler bound for the simulated cases of section D, and for any-trust (watcher) committees")
def sb(n, c, k, phi, need):
    K = n * k // c
    lp = lg_ge(c, need, phi)
    base = lg_c(n, int(phi * n))
    last = K
    for mm in range(K, -1, -1):
        if base + lg_c(K, mm) + mm * lp <= -10:
            last = mm
        else:
            break
    return last / K
print("   n=1200, c=30, captured at 18, phi=1/3: k -> sampler bound (random seating), greedy (section D)")
print("     " + "  ".join(f"k={k}: {min(sb(1200, 30, k, 1/3, 18), 0.556):.3f}" for k in (1, 2, 4, 8, 16, 32, 64)))
print("   any-trust committees (captured only when ALL c seats are corrupt), adversary sees the seating, phi = 1/3 or 1/2:")
for c, phi in ((26, 1/3), (40, 0.5)):
    line = f"     c={c}, phi={phi:.2f}: counting bound {phi:.3f};"
    for k in (1, 2, 4, 8, 16, 43):
        line += f"  k={k}: {min(sb(100000, c, k, phi, c), phi):.4f}"
    print(line)
print("   (the bound is on the FRACTION of committees captured; any one named committee is still capturable with c corruptions)")
