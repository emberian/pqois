#!/usr/bin/env python3
"""Arithmetic behind docs/design/{limits,architectures}.md. Run: python3 -I costs.py > costs.out

Every constant is named here with its source. Nothing is measured; these are models.
"""
from math import ceil, log, log2, exp, lgamma

# ---- constants (source in comment) ----
WOTS = 952          # B, one-time hash signature, Alpenglow v1.2 Table 13 (via prior-art F s1.3)
WOTS_PK = 24        # B, pre-registered one-time key (same source)
MLDSA65 = 3309      # B, FIPS 204 (via prior-art report s0)
HASH = 32           # B
MAC_MSG = 64        # B, GUESS: type+view+32 B digest+16..24 B MAC for an unsigned agreement message
VA_MSGS = 13        # messages per validator per peer per view, 2609.32985 Thm C.9 (13 n (n-1) total)
SEED_REL = 64       # B, construction A release (pqtr-sched README via L13 s1.2)
TSKE_REL = 2560     # B, pqtr-tske report s3 table
TMLKEM_REL = 1152   # B, pqtr-mpc-fix report s0
MLKEM_CT = 1088     # B, FIPS 203 ML-KEM-768 ciphertext
A_WRAP = 1088 + 48  # B per member, construction A (L13 s1.2)
SNARK_AGG = 227_000 # B, leanXMSS+leanVM aggregate at n=1000 (prior-art report s5.2)

def tail_ge(c, p, k):
    """P[Bin(c,p) >= k], summed in log space"""
    lp, lq = log(p), log(1-p)
    tot = 0.0
    for i in range(k, c+1):
        tot += exp(lgamma(c+1) - lgamma(i+1) - lgamma(c-i+1) + i*lp + (c-i)*lq)
    return tot

def min_committee(phi, tau, sec, cmax=9000, step=1):
    """smallest c with P[#corrupt >= ceil(tau*c)] <= 2^-sec; tau=1 means all corrupt (any-trust)."""
    c = 1
    while c <= cmax:
        k = c if tau >= 1 else int(tau * c) + 1   # strictly more than tau*c corrupt breaks it
        if k > c: k = c
        if tail_ge(c, phi, k) <= 2.0**(-sec):
            return c
        c += step
    return None

def fmt(b):
    for u, s in ((1e12, 'TB'), (1e9, 'GB'), (1e6, 'MB'), (1e3, 'kB')):
        if b >= u: return f"{b/u:.2f} {s}"
    return f"{b:.0f} B"

print("== 1. Sampled committee sizes (static corruption fraction phi of the population, binomial) ==")
print("job: any-trust = not all corrupt; majority = corrupt <= 1/2; bft = corrupt <= 1/3 of the sample")
for sec in (40, 64):
    print(f"-- failure <= 2^-{sec} per committee")
    for phi in (0.10, 0.20, 0.25, 1/3, 0.40, 0.50):
        row = [f"phi={phi:.2f}"]
        row.append(f"any-trust c={min_committee(phi, 1, sec)}")
        for name, tau in (("majority", 0.5), ("bft", 1/3)):
            if phi >= tau:
                row.append(f"{name}: impossible")
            else:
                c = min_committee(phi, tau, sec, step=1 if phi < tau - 0.1 else 3)
                row.append(f"{name} c={c}")
        print("  " + "; ".join(row))

print()
print("== 2. Architecture A: flat validator set, per-validator inbound bytes per block ==")
print("model: (n-1) * [VA_MSGS*MAC_MSG unsigned + (WOTS+HASH) signed COMMIT + release share]")
for n in (30, 100, 300, 1000, 3000, 10_000):
    base = (n-1) * (VA_MSGS*MAC_MSG + WOTS + HASH)
    for name, rel in (("seed", SEED_REL), ("tML-KEM", TMLKEM_REL), ("TSKE", TSKE_REL)):
        per = base + (n-1)*rel
        if name == "seed":
            line = f"n={n:>6}: msgs/view<= {VA_MSGS*n*(n-1):>12,}; per validator {fmt(per)} (seed share)"
        else:
            line += f", {fmt(per)} ({name})"
    tot = n * (base + (n-1)*SEED_REL)
    line += f"; total/block {fmt(tot)}; at 2 blocks/s {8*2*(base+(n-1)*SEED_REL)/1e6:.1f} Mbit/s per validator"
    print("  " + line)
print("  one-time vote keys per epoch (2 signed types x 18,000 slots x 24 B per validator, sent to all):")
for n in (100, 1000, 10_000):
    print(f"   n={n}: each validator stores {fmt(n*2*18000*WOTS_PK)}")
print("  finality certificate for outsiders: list of ceil(2n/3)+1 WOTS, or one hash-SNARK aggregate")
for n in (30, 100, 300, 1000, 10_000):
    q = (2*n)//3 + 1
    print(f"   n={n}: list {fmt(q*WOTS)} (ML-DSA-65 list {fmt(q*MLDSA65)}); aggregate ~{fmt(SNARK_AGG)} at n~1000")
print("  construction A ciphertext (one leaf, all validators): n*(1088+48)")
for n in (4, 7, 16, 30, 100, 1000):
    print(f"   n={n}: {fmt(n*A_WRAP)}")

print()
print("== 3. Architecture B: notarizing base + small instances ==")
ITEM = 2*HASH + 8  # (object/instance id, successor digest, seq)
print(f"notarization item = {ITEM} B (id, digest, seq). Base n_b validators, cut every T s.")
for nb in (30, 100, 300):
    cutcost = (nb-1) * (VA_MSGS*MAC_MSG + WOTS + HASH + SEED_REL)
    print(f"  n_b={nb}: one cut costs each base validator {fmt(cutcost)} inbound regardless of how many items it covers")
    for rate in (1e2, 1e4, 1e5):
        print(f"     {rate:>8,.0f} items/s: item traffic {8*rate*ITEM/1e6:.2f} Mbit/s per base validator; "
              f"at T=1 s the cut's agreement cost per item is {cutcost/rate:.1f} B")
print("  instance of k participants, one joint decision (same per-view model, n=k), per participant:")
for k in (2, 4, 7, 16, 30):
    per = (k-1) * (VA_MSGS*MAC_MSG + WOTS + HASH + SEED_REL)
    print(f"   k={k}: {fmt(per)} per participant, {fmt(k*per)} total; sealed bid to the group with construction A: {fmt(k*A_WRAP)}")
print("  proof to a third party that object X has head h at cut c: Merkle path + cut certificate")
for nb in (30, 100, 300):
    q = (2*nb)//3 + 1
    for items in (1e6, 1e9):
        print(f"   n_b={nb}, {items:.0e} live objects: {fmt(ceil(log2(items))*HASH)} path + {fmt(q*WOTS)} certificate (shared by every proof at that cut)")

print()
print("== 4. Architecture C: recursive groups of size g over a population N ==")
print("depth d = ceil(log_g N) levels of assemblies above the leaf groups; every decision is a size-g agreement")
for g in (30, 100):
    q = (2*g)//3 + 1
    per_local = (g-1) * (VA_MSGS*MAC_MSG + WOTS + HASH + SEED_REL)
    for N in (1e3, 1e4, 1e6, 1e9):
        d = max(1, ceil(log(N)/log(g)) - 1)
        groups = N / g
        assemblies = sum(N / g**(l+1) for l in range(1, d+1))
        # per epoch: every leaf group and every assembly runs one agreement on its head; each child sends head+cert up
        total_epoch = (groups + assemblies) * g * per_local + (groups + assemblies) * (HASH + q*WOTS)
        flat = N * (N-1) * (VA_MSGS*MAC_MSG + WOTS + HASH + SEED_REL)
        lc = (d+1) * q * WOTS + (d+1) * ceil(log2(g)) * HASH
        print(f"  g={g:>3} N={N:>6.0e}: depth {d}; per member per local decision {fmt(per_local)}; "
              f"global cut per epoch: total {fmt(total_epoch)} = {fmt(total_epoch/N)} per node "
              f"(flat one-set agreement would be {fmt(flat)} total, {fmt(flat/N)} per node); "
              f"light-client proof {fmt(lc)}")
print("  cross-group atomic decision touching m groups whose lowest common assembly is at level L: (m + L) size-g agreements")
for g in (30, 100):
    per_local = (g-1) * (VA_MSGS*MAC_MSG + WOTS + HASH + SEED_REL)
    for m, L in ((2, 1), (2, 3), (5, 2)):
        print(f"   g={g} m={m} L={L}: {fmt((m+L)*g*per_local)} total")

print()
print("== 5. Message counts per global decision, by mechanism (messages, not bytes) ==")
for N in (1e2, 1e3, 1e4, 1e6):
    n2 = VA_MSGS * N * (N-1)
    gossip = N * log2(N)                # epidemic dissemination, O(N log N)
    snow = N * 20 * 20                  # sampled voting: k=20 peers, 20 rounds (GUESS parameters of the Snow family)
    ks = N * (N**0.5) * log2(N)         # King-Saia: O~(sqrt N) bits per processor; shown as sqrt(N) log N messages
    tree = N * log2(N)**2               # Boyle-Cohen-Goel: polylog per party (shown as log^2 N)
    rec = (N/100 + N/100/99) * 100*99*VA_MSGS if N >= 100 else n2  # recursive g=100 groups, one agreement each
    print(f"  N={N:>6.0e}: all-to-all view agreement {n2:.2e}; gossip {gossip:.2e}; sampled voting {snow:.2e}; "
          f"sqrt-N {ks:.2e}; polylog tree {tree:.2e}; recursive g=100 {rec:.2e}")

print()
print("== 6. The brain, as numbers (from memory; order of magnitude only) ==")
neurons, syn = 8.6e10, 1.5e14
print(f"  neurons {neurons:.1e}, synapses {syn:.1e}: mean degree {syn/neurons:.0f}; edges = N^{log(syn)/log(neurons):.2f}; "
      f"fraction of possible pairs connected {syn/(neurons**2/2):.1e}")
print(f"  a full mesh would need {neurons**2/2:.1e} edges; ratio {neurons**2/2/syn:.1e}")
print(f"  mean degree as a power of N: N^{log(syn/neurons)/log(neurons):.2f}")

print()
print("== 7. Data availability sampling (2D Reed-Solomon, Al-Bassam et al.): withholding needs >= ~1/4 of shares ==")
for s in (15, 30, 73, 100):
    print(f"  s={s} samples: P[miss an unavailable block] <= (3/4)^s = 2^{s*log2(0.75):.1f}")
print("  any-trust replication: all c holders corrupt/withholding at phi=1/3: 3^-c: c=26 -> 2^%.0f, c=41 -> 2^%.0f" % (-26*log2(3), -41*log2(3)))

print()
print("== 8. A sortition-drawn assembly of g members: log2 P[more than g/3 corrupt] and log2 P[more than g/2 corrupt] ==")
for g in (30, 100, 300, 1000):
    row = [f"g={g:>4}"]
    for phi in (0.05, 0.10, 0.20, 0.25, 1/3):
        p3 = tail_ge(g, phi, g//3 + 1)
        p2 = tail_ge(g, phi, g//2 + 1)
        l2 = lambda x: f"2^{log2(x):.0f}" if x > 0 else "<2^-1000"
        row.append(f"phi={phi:.2f}: 1/3 -> {l2(p3)}, 1/2 -> {l2(p2)}")
    print("  " + "; ".join(row))
print("  assemblies per year at one draw per day per assembly: multiply by 365 x (number of assemblies); 10^4 assemblies -> add 22 bits")
