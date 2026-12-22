"""Q3: assemblies that fold in what arrived from other assemblies (the rolling witness union).
python3 -I q3_fold.py
Setting (committees.md D1/D2): assemblies of 171 speak-once seats, quorum 0.8, J shards per slot,
1 s slots, safety designed for a pool one-third corrupt (2^-40).
A seat's one vote names, for every shard tag it has seen, the one digest it saw first.
Support for (shard i, slot s, digest d) = seats, of any shard, seated in slots s..s+t, whose vote names d.
Tier (N, T): d is tier-final when T of those N seats support it; two conflicting tier-final digests
need 2T - N seats that signed twice."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from math import log2, ceil, exp, lgamma, log, inf
from tails import lg_ge, lg_le, p_ge, p_le, min_cut, kl, fmt

C = 171
PHI = 1/3
VOTE = 1660      # committees.md model: 952 B one-time signature + 608 B ticket + 100 B framing
print("== A. Tiers: union of N seats; smallest double-signer cut m with P[Bin(N,1/3) >= m] <= 2^-40;")
print("   quorum T = ceil((N+m)/2); the tier tolerates N - T missing supporters")
print("        N  | cut m (seats that must sign twice) | T      rho'  | tolerated missing | lg P[unsafe] at rho'=0.80 | slots to reach N at J = 1 / 10 / 47")
tiers = {}
for N in (171, 342, 513, 855, 1710, 3420, 8037, 17100, 85500):
    m = min_cut(N, PHI, 40.0)
    T = (N + m + 1) // 2
    tiers[N] = (m, T)
    l80 = lg_ge(N, 2 * ceil(0.8 * N) - N, PHI)
    sl = [max(0, ceil(N / (J * C)) - 1) for J in (1, 10, 47)]
    print(f"   {N:7d} |          {m:6d}                    | {T:6d} {T/N:.3f} |     {(N-T)/N:6.1%}       |        {l80:9.1f}          |   {sl[0]:4d} / {sl[1]:3d} / {sl[2]:3d}  (slots after the item's own)")

print()
print("== B. Healing: P[an honestly proposed item is final] when a share a of seats is silent")
print("   slot certificate alone = 137 of its own 171. Fold: own 171 seats plus the next t slots' seats in all J shards;")
print("   same-slot seats of other shards are not counted (they may not have seen the digest); later seats support w.p. 1-a")
print("     a    | own cert | J=1: t=1   t=2   t=4   t=14 | J=10: t=1   t=2  | J=47: t=1")
for a in (0.10, 0.15, 0.20, 0.25, 0.28):
    own = p_le(C, C - 137, a)
    row = f"   {a:.2f}  |  {own:.4f}  |"
    for J, ts in ((1, (1, 2, 4, 14)), (10, (1, 2)), (47, (1,))):
        for t in ts:
            N = C + t * J * C
            m = min_cut(N, PHI, 40.0); T = (N + m + 1) // 2
            row += f" {p_le(N, N - T, a):.4f}"
        row += " |"
    print(row)
print("   (each tier is sized for 2^-40 against one third corrupt, as the slot certificate is)")

print()
print("== C. What a captured or bought assembly can do")
print("   slot certificate: 103 of 171 seats sign twice -> two certificates. To make both digests tier-final:")
for J in (1, 10, 47):
    for t in (1, 4):
        N = C + t * J * C
        m, T = min_cut(N, PHI, 40.0), None
        print(f"     J={J:2d}, t={t}: N={N:6d}: {m:6d} double-signing seats (x{m/103:.1f} the slot cut), every one self-incriminating")
print("   split attack: an equivocating batcher with a network adversary can give each digest at most")
print(f"     phi + (1-phi)/2 = {PHI + (1-PHI)/2:.3f} of the window's seats; every tier above needs rho' > that, so neither is final,")
print("     both digests are public within one slot, and the tag goes to the arbiter as an equivocation (a presence).")

print()
print("== D. Private sortition makes N random. Example: expected 1,710 seats, corrupt ~ Poisson(570), honest ~ Poisson(1140),")
print("   absolute threshold T. Two conflicting tier-final digests need 2*corrupt + honest >= 2T.")
def ln_pois(lam, k):
    return -lam + k * log(lam) - lgamma(k + 1)
def lg_viol(T, lc=570.0, lh=1140.0):
    # sum over corrupt count x of P[x] * P[honest >= 2T - 2x]
    tot = 0.0
    # precompute honest upper tail
    hmax = int(lh + 60 * lh ** 0.5)
    pm = [exp(ln_pois(lh, k)) for k in range(hmax + 1)]
    tail = [0.0] * (hmax + 2)
    for k in range(hmax, -1, -1):
        tail[k] = tail[k + 1] + pm[k]
    for x in range(0, int(lc + 60 * lc ** 0.5)):
        need = 2 * T - 2 * x
        ph = 1.0 if need <= 0 else (tail[need] if need <= hmax else 0.0)
        tot += exp(ln_pois(lc, x)) * ph
    return log2(tot) if tot > 0 else -inf
def p_live(T, a, lam=1710.0):
    # supporters ~ Poisson(lam*(1-a)); live if >= T
    mu = lam * (1 - a)
    s = 0.0
    for k in range(0, T):
        s += exp(ln_pois(mu, k))
    return 1 - s
print("       T   | T/1710 | lg P[unsafe] (Poisson seats) | fixed-N binomial with the same T | P[live] at a = 15% / 20% / 25%")
for T in (1283, 1326, 1368, 1411):
    print(f"     {T:5d} | {T/1710:.3f}  |        {lg_viol(T):8.1f}            |          {lg_ge(1710, 2*T-1710, PHI):8.1f}              |  " + " / ".join(f"{p_live(T, a):.4f}" for a in (0.15, 0.20, 0.25)))

print()
print("== E. Bytes")
for J in (1, 10, 47):
    print(f"   J={J:2d}: view vector in full = {32*J:5d} B per vote ({32*J/VOTE:6.1%} of a {VOTE} B vote); as one 32 B view hash when views coincide: {32/VOTE:.1%}")
    print(f"         digest announcements a seat must hear per slot: {J} x (32 + 952 + 608) B = {J*1592/1000:.1f} kB")
for N in (1881, 8208):
    m = min_cut(N, PHI, 40.0); T = (N + m + 1) // 2
    path = 32 * ceil(log2(47))
    print(f"   explicit tier proof for an outsider, N={N}: {T} votes x ({VOTE} + {path} B path) = {T*(VOTE+path)/1e6:.2f} MB  (slot certificate: {137*VOTE/1000:.0f} kB)")

print()
print("== F. Against depth (committees.md 2.4 item 2: K consecutive slot certificates, AND)")
print("   depth K: lg P[unsafe] = 40.7*K bits, bribery cut 103*K seats, but each slot still stalls above 20% silent.")
print("   fold over the same K slots of one shard (J = 1), and over K slots of J = 10 shards:")
print("     K | depth-K AND: lg unsafe, cut | fold J=1: N, cut m, tolerated missing | fold J=10: N, cut m, tolerated missing")
for K in (1, 2, 4, 8, 16):
    N1 = K * C; m1 = min_cut(N1, PHI, 40.0); T1 = (N1 + m1 + 1) // 2
    N10 = C + (K - 1) * 10 * C if K > 1 else C
    m10 = min_cut(N10, PHI, 40.0); T10 = (N10 + m10 + 1) // 2
    print(f"   {K:4d} |   {-40.7*K:8.1f}, {103*K:5d}       | {N1:6d} {m1:6d} {(N1-T1)/N1:6.1%}              | {N10:6d} {m10:6d} {(N10-T10)/N10:6.1%}")
print("   fold at a FIXED quorum of 0.8 over N seats: lg P[unsafe]")
for N in (171, 342, 684, 1368, 1881):
    print(f"     N={N:5d}: {lg_ge(N, 2*ceil(0.8*N)-N, PHI):8.1f} (cut {2*ceil(0.8*N)-N})")

print()
print("== G. The same tiers when seat counts are Poisson (private lottery: each member wins independently)")
print("   corrupt ~ Poisson(N/3), honest ~ Poisson(2N/3); absolute threshold T; unsafe iff honest + 2*corrupt >= 2T.")
print("   Check against Algorand (2,000 expected seats, 80% honest, T = 0.685*2000): ", end="")
print(f"lg P = {lg_viol(1370, 400.0, 1600.0):.1f} (their 5e-9 is 2^-27.6)")
def min_T(N, lam=40.0):
    lo, hi = int(N * 0.6), int(N * 1.3)
    while lo < hi:
        mid = (lo + hi) // 2
        if lg_viol(mid, N / 3, 2 * N / 3) <= -lam:
            hi = mid
        else:
            lo = mid + 1
    return lo
def max_a(N, T, target=0.99):
    best = None
    for i in range(0, 400):
        a = i / 1000
        if p_live(T, a, float(N)) >= target:
            best = a
        else:
            break
    return best
print("   expected N | T for 2^-40 | T/N   | largest silent share with P[live] >= 0.99 | fixed-count tier (section A): T/N, tolerated")
for N in (171, 342, 513, 855, 1710, 3420, 8037, 17100):
    T = min_T(N)
    a = max_a(N, T)
    m, Tf = tiers[N]
    print(f"   {N:8d}   |   {T:6d}    | {T/N:.3f} |        {('%.1f%%' % (100*a)) if a is not None else 'none (T above the expected count)':>10s}                        |   {Tf/N:.3f}, {(N-Tf)/N:.1%}")
print("   single assembly, expected 171 seats, T = 137: lg P[unsafe] =", f"{lg_viol(137, 57.0, 114.0):.1f}")
for rho in (0.8, 0.85, 0.9):
    for Nn in (171, 400, 800, 1200, 2000, 4000):
        pass
print("   expected seats needed for 2^-40 at threshold ratio rho (Poisson counts), with P[live] at 5% / 10% / 15% silent:")
for rho in (0.80, 0.85, 0.90, 0.95):
    N = 50
    while N < 20000:
        T = ceil(rho * N)
        if lg_viol(T, N / 3, 2 * N / 3) <= -40:
            break
        N = int(N * 1.03) + 1
    print(f"     rho={rho:.2f}: about {N:5d} seats;  P[live] = " + " / ".join(f"{p_live(ceil(rho*N), a, float(N)):.3f}" for a in (0.05, 0.10, 0.15)))
print("   single assembly, expected 171 seats, T = 137, Poisson counts: P[live] at 5% / 10% / 15% silent = "
      + " / ".join(f"{p_live(137, a, 171.0):.3f}" for a in (0.05, 0.10, 0.15)))

print()
print("== H. Same-slot fold: one signer body of N seats per slot names the digests of all J shards (one vote per seat)")
print("   per-tag double-signer cut m(N) at 2^-40, quorum T/N, tolerated missing; votes per shard-batch = N/J")
print("        N  |  cut  |  T/N  | tolerated | votes per batch at J = 1 / 10 / 47 | D1 today: 171 per batch, cut 103, tolerated 19.9%")
for N in (171, 342, 855, 1710, 8037):
    m, T = tiers[N] if N in tiers else (min_cut(N, PHI, 40.0), None)
    if T is None:
        T = (N + m + 1) // 2
    print(f"   {N:7d} | {m:5d} | {T/N:.3f} |   {(N-T)/N:5.1%}   |   {N:5d} / {N/10:7.1f} / {N/47:7.1f}")
print("   per-position certificate: T x (1660 + 32*ceil(log2 J)) B:")
for N, J in ((171, 10), (171, 47), (1710, 10), (8037, 47)):
    m = min_cut(N, PHI, 40.0); T = (N + m + 1) // 2
    print(f"     N={N:5d}, J={J:2d}: {T*(VOTE + 32*ceil(log2(J)))/1e3:8.0f} kB for one tag; the same {T} signatures serve all {J} tags")

print()
print("== I. Two rules for one tag: when is a larger, later window allowed to finish what a smaller one could not?")
print("   rule a: T_a of the N_a seats. rule b: T_b of N_b (N_a inside N_b) AND at least k of the N_a seats.")
print("   a-final d and b-final d' need at least  T_a + k - N_a  double signers among the N_a seats.")
print("   Without a quota (k = what counting forces): N_a = 1710, T_a = 1211; N_b = 3420, T_b = 2379 ->",
      f"{1211 + (2379 - 1710) - 1710} double signers suffice (cut 711 falls to 170)")
print("   own assembly c = 171, fast quorum q_A, healing quota k_own = 171 + 103 - q_A (cross cut 103, 2^-40.7):")
print("     q_A  k_own | fast-fast cut | P[fast final] a=3% 5% 10% 15% | P[own quota met] a=15% 20% 25% 30%")
for qA in (137, 146, 154, 162, 171):
    k = 171 + 103 - qA
    pf = [p_le(171, 171 - qA, a) for a in (0.03, 0.05, 0.10, 0.15)]
    pk = [p_le(171, 171 - k, a) for a in (0.15, 0.20, 0.25, 0.30)]
    print(f"     {qA:3d}   {k:3d}  |     {2*qA-171:3d}       |   " + " ".join(f"{x:.3f}" for x in pf) + "     |   " + " ".join(f"{x:.3f}" for x in pk))

print()
print("== J. Announce-then-vote (roster fixed one step earlier; silent-at-announce seats leave the denominator)")
print("   corrupt seats ~ Poisson(57) all announce; honest ~ Poisson(114 (1-a)); quorum 0.8 of the certified roster;")
print("   unsafe iff corrupt >= 0.6 * roster.  lg P[unsafe] by long-term offline share a of honest members:")
def lg_roster_unsafe(a, lc=57.0, lh=114.0, rho=0.8):
    mu = lh * (1 - a)
    tot = 0.0
    hmax = int(mu + 40 * mu ** 0.5) + 5
    ph = [exp(ln_pois(mu, k)) for k in range(hmax + 1)]
    for c in range(0, 400):
        pc = exp(ln_pois(lc, c))
        # unsafe iff c >= (2rho-1)(c+h)  <=>  h <= c*(2-2rho)/(2rho-1)
        hlim = int(c * (2 - 2 * rho) / (2 * rho - 1) + 1e-9)
        tot += pc * sum(ph[: min(hlim, hmax) + 1])
    return log2(tot) if tot > 0 else -inf
print("     " + "  ".join(f"a={a:.2f}: {lg_roster_unsafe(a):.1f}" for a in (0.0, 0.10, 0.20, 0.30, 0.40, 0.50)))
print("   same with 3x the seats (171/342/513 expected):")
for mult in (1, 2, 3):
    print(f"     expected {171*mult}: " + "  ".join(f"a={a:.2f}: {lg_roster_unsafe(a, 57.0*mult, 114.0*mult):.1f}" for a in (0.0, 0.10, 0.20, 0.30, 0.40)))
