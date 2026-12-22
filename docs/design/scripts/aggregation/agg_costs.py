#!/usr/bin/env python3
"""Cost model behind docs/design/aggregation.md.  Run: python3 -I agg_costs.py > agg_costs.out

A model with named constants.  Each constant carries its source.  Nothing here is a measurement;
measured Dovetail runs on our own hardware are in demo/ beside this file and are read in section 12
if demo/measured.json exists.
"""
import json, os
from math import ceil, log2

# ----------------------------------------------------------------------------------------------
# Constants
# ----------------------------------------------------------------------------------------------
# Dovetail Table 6 (paper lines 2494-2535 of the paperbin .txt; README of a16z/dovetail @2beef369).
# Apple M5 Max, 18 prover threads, 1 verifier thread, distinct keys, medians of 24 back-to-back runs.
# batch -> (proof bytes, prove s, verify s (1 thread), native verify s (1 thread), peak GiB)
DOVETAIL = {
 44: {256:(106269,0.165,0.0236,0.0026,0.31), 512:(107840,0.205,0.0191,0.0053,0.39),
      1024:(108085,0.214,0.0247,0.0106,0.36), 2048:(109297,0.262,0.0347,0.0213,0.56),
      4096:(110402,0.358,0.0616,0.0428,0.96), 8192:(111629,0.507,0.0849,0.0917,1.40),
      16384:(112763,0.778,0.1522,0.1802,2.26), 32768:(113566,1.354,0.2848,0.3513,4.37),
      65536:(115754,2.714,0.5353,0.7232,8.24)},
 65: {256:(107461,0.213,0.0356,0.0047,0.35), 512:(109035,0.266,0.0293,0.0098,0.40),
      1024:(109261,0.252,0.0367,0.0195,0.37), 2048:(110552,0.336,0.0559,0.0391,0.66),
      4096:(111580,0.437,0.0992,0.0812,1.13), 8192:(112563,0.646,0.1395,0.1561,1.75),
      16384:(113552,1.032,0.2532,0.2978,2.88), 32768:(114558,1.856,0.4586,0.5753,5.45),
      65536:(116508,4.622,0.8537,1.1494,10.46)},
}
SIG = {44: 2420, 65: 3309, 87: 4627}       # FIPS 204 signature bytes (Dovetail Table 2)
PK  = {44: 1312, 65: 1952, 87: 2592}       # FIPS 204 public key bytes (Dovetail Table 2)
DT_MIN, DT_MAX = 256, 65536                # supported batch sizes: powers of two in this range
DT_1T_PROVE_32768_44 = 11.31               # s, one thread, 32,768 ML-DSA-44 (Dovetail Table 7)
DT_KEYPASS_SHARE = 0.67                    # share of 1-thread verify in the per-distinct-key stage at 32,768 (Dovetail s5.3)

WOTS = 952            # B, one-time hash vote signature, Alpenglow v1.2 Table 13 (prior-art F s1.3)
WOTS_PKT = 1036       # B, notar vote packet (Alpenglow v1.2 Table 24, via F s1.3)
REVEAL_PKT = 76       # B, final/skip vote packet: 24 B preimage reveal (same source)
WOTS_OUT = 952+24+19*24   # B, one-time signature + key + 19-level path for an outside verifier (F s2 row 3)
LEANXMSS = 2404       # B, leanXMSS Keccak instance signature (F s2 row 6)
# leanVM aggregates: EIP-8292 "production setting" sizes (fetched 2026-12-21) and README figures
LEANVM = {125: 185*1024, 250: 194*1024, 500: 206*1024, 1000: 227*1024}
LEANVM_1300 = (252*1024, 0.746)   # B, s on an M4 Max, 128-bit ROM without a proximity-gap conjecture (qsag-lit s3; leanVM README Dec 2026)
LEANVM_MERGE = (321*1024, 0.158)  # B, s for one 2->1 merge, M4 Max (leanVM README via sub-lane G)
LEANVM_M2AIR_1500 = 2.24          # s, 5 leaves of 300 + merge on an 8 GB M2 MacBook Air (ethresear.ch 26227, 2026-11-08)
MAC_MSG = 64          # B, GUESS carried from scripts/costs.py: unsigned agreement message
VA_MSGS = 13          # messages per validator per peer per view, Generic Simplex 1/3-VA (2609.32985 Thm C.9)
HASH = 32
VOTE_HDR = 100        # B, GUESS: view, digest, sender, framing around a vote signature
PATH = 32             # B per Merkle level

def fmt(b):
    for u, s in ((1e12,'TB'),(1e9,'GB'),(1e6,'MB'),(1e3,'kB')):
        if b >= u: return f"{b/u:.2f} {s}"
    return f"{b:.0f} B"
def q_of(n): return 2*((n-1)//3)+1                 # 2f+1 with n = 3f+1 (or the largest f with 3f+1 <= n)
def batch(q):                                      # (number of proofs, batch size of each) for q signatures
    if q <= DT_MAX: return 1, max(DT_MIN, 1 << (q-1).bit_length())
    return ceil(q/DT_MAX), DT_MAX
def dt(ps, q):
    """(proof bytes, prove s with one M5 Max per proof in parallel, verify s on one thread, sum of prove s)"""
    k, N = batch(q); b, p, v, nat, mem = DOVETAIL[ps][N]
    if k == 1: return b, p, v, p
    return k*b, p, k*v, k*p

# ----------------------------------------------------------------------------------------------
print("== 1. One quorum certificate: list against aggregate ==")
print("q = 2f+1 signers.  Dovetail pads to the next power of two >= 256; statement = signer bitmap (n/8 B).")
print(f"{'n':>7} {'q':>6} | {'list OTS':>9} {'list OTS, outside':>17} {'list ML-DSA-44':>14} {'list ML-DSA-65':>14} | {'Dovetail-44':>11} {'Dovetail-65':>11} {'batch':>6} | leanVM")
for n in (4, 16, 31, 64, 100, 151, 301, 1000, 3001, 10_000, 30_001, 100_000, 1_000_000):
    q = q_of(n)
    d44 = dt(44,q)[0] + ceil(n/8); d65 = dt(65,q)[0] + ceil(n/8); k,N = batch(q)
    lv = min((s for s in LEANVM if s >= q), default=None)
    lvs = fmt(LEANVM[lv]) if lv else ("~"+fmt(LEANVM_1300[0])+"+" if q <= 1500 else "tree of merges")
    print(f"{n:>7} {q:>6} | {fmt(q*WOTS):>9} {fmt(q*WOTS_OUT):>17} {fmt(q*SIG[44]):>14} {fmt(q*SIG[65]):>14} | {fmt(d44):>11} {fmt(d65):>11} {str(k)+'x'+str(N):>6} | {lvs}")
print("crossover (smallest n at which the Dovetail certificate is smaller than the list):")
for name, per, ps in (("OTS 952 B in-protocol", WOTS, 44), ("OTS for an outside verifier (1,432 B)", WOTS_OUT, 44),
                      ("ML-DSA-44 list", SIG[44], 44), ("ML-DSA-65 list", SIG[65], 65)):
    n = 4
    while q_of(n)*per <= dt(ps, q_of(n))[0] + ceil(n/8): n += 3
    print(f"  {name}: n = {n} (q = {q_of(n)})")

# ----------------------------------------------------------------------------------------------
print()
print("== 2. Vote-and-certificate traffic per decided block (block payload excluded) ==")
print("flat-OTS: every validator sends a 1,036 B notar vote and a 76 B final reveal to every other (Quantumglow-style).")
print("flat-ML-DSA-65: two all-to-all vote steps with ML-DSA-65.   simplex-sigfree: 13 unsigned 64 B messages per peer + one signed COMMIT (scripts/costs.py model).")
print("linear-list: votes to one collector, which relays the q-signature list to all (HotStuff shape without aggregation).")
print("linear-Dovetail: votes to one collector, which relays one aggregate.  linear-leanVM: same with leanXMSS votes and a leanVM aggregate (252 KiB taken flat above 1,000 signers).")
hdr = f"{'n':>7} | {'protocol':<18} {'per validator in':>16} {'collector in':>12} {'collector out':>13} {'total':>10} {'messages':>13}"
print(hdr)
def rows(n):
    q = q_of(n); out = []
    per = (n-1)*(WOTS_PKT+REVEAL_PKT)
    out.append(("flat-OTS", per, per, per, n*per, 2*n*(n-1)))
    per = (n-1)*2*(SIG[65]+VOTE_HDR)
    out.append(("flat-ML-DSA-65", per, per, per, n*per, 2*n*(n-1)))
    per = (n-1)*(VA_MSGS*MAC_MSG + WOTS + HASH)
    out.append(("simplex-sigfree", per, per, per, n*per, VA_MSGS*n*(n-1)))
    for ps in (65,):
        lst = q*SIG[ps] + ceil(n/8)
        out.append((f"linear-list-{ps}", lst, n*(SIG[ps]+VOTE_HDR), n*lst, n*lst + n*(SIG[ps]+VOTE_HDR), 2*n))
    for ps in (44, 65):
        cert = dt(ps,q)[0] + ceil(n/8)
        out.append((f"linear-Dovetail-{ps}", cert, n*(SIG[ps]+VOTE_HDR), n*cert, n*cert + n*(SIG[ps]+VOTE_HDR), 2*n))
    lv = LEANVM.get(min((s for s in LEANVM if s >= q), default=0), LEANVM_1300[0]) + ceil(n/8)
    out.append(("linear-leanVM", lv, n*(LEANXMSS+VOTE_HDR), n*lv, n*lv + n*(LEANXMSS+VOTE_HDR), 2*n))
    return out
for n in (100, 301, 1000, 3001, 10_000, 100_000):
    for name, pv, cin, cout, tot, msgs in rows(n):
        print(f"{n:>7} | {name:<18} {fmt(pv):>16} {fmt(cin):>12} {fmt(cout):>13} {fmt(tot):>10} {msgs:>13,}")
    print()
print("ratios, per-validator inbound, flat-OTS over linear-Dovetail-44 and flat-ML-DSA-65 over linear-Dovetail-65:")
for n in (100, 301, 1000, 3001, 10_000, 100_000):
    r = {name: pv for name, pv, *_ in rows(n)}
    print(f"  n={n:>7}: {r['flat-OTS']/r['linear-Dovetail-44']:.1f}x, {r['flat-ML-DSA-65']/r['linear-Dovetail-65']:.1f}x; simplex-sigfree over Dovetail-44: {r['simplex-sigfree']/r['linear-Dovetail-44']:.1f}x")

# ----------------------------------------------------------------------------------------------
print()
print("== 3. Ducros-Loss-Rambaud Thm 13 accounting: transmissions in a fault-free synchronous view ==")
print("The theorem counts each signature in a bundle separately and each plain message once; bound eps*n*t/3.")
print("An aggregate is one message that is evidence of q signers; the idealized-signature model has no such object.")
for n in (100, 1000, 10_000):
    t = (n-1)//3; q = q_of(n)
    print(f"  n={n}: n*t/3 = {n*t//3:,}; flat votes: {n*(n-1):,} signature transmissions per step; "
          f"linear-list: {n + n*q:,}; linear-aggregate: {n:,} signatures to the collector + {n:,} aggregates")

# ----------------------------------------------------------------------------------------------
print()
print("== 4. Latency of the chained two-phase linear protocol with a proving collector ==")
print("view = delta (proposal out) + delta (votes in) + check votes natively + prove.  A block commits when the QC of its child is seen:")
print("commit latency from proposal ~ 5 delta + 2 (check + prove) + QC check.  All-to-all three-step protocols: ~3 delta.")
print("prove = Dovetail Table 6 (M5 Max, 18 threads); native check and QC check = Table 6, one thread.")
for ps in (44, 65):
    print(f"-- ML-DSA-{ps}")
    print(f"{'n':>7} {'batch':>8} {'prove s':>8} {'native check s':>14} {'QC check s':>10} | view, commit at delta=50 ms | view, commit at delta=150 ms | flat 3-delta")
    for n in (100, 301, 1000, 3001, 10_000, 30_001, 98_000):
        q = q_of(n); k, N = batch(q); b, p, v, tot = dt(ps, q)
        nat = DOVETAIL[ps][N][3] * n / N       # checking all n incoming votes natively, one thread
        line = f"{n:>7} {str(k)+'x'+str(N):>8} {p:>8.3f} {nat:>14.3f} {v:>10.3f} |"
        for d in (0.05, 0.15):
            view = 2*d + nat + p; commit = 5*d + 2*(nat+p) + v
            line += f" {view:5.2f} s, {commit:5.2f} s          |"
        print(line + f" {3*0.05:.2f} / {3*0.15:.2f} s")

# ----------------------------------------------------------------------------------------------
print()
print("== 5. View change with aggregates (Jolteon / Fast-HotStuff shape) ==")
print("A timeout certificate is q timeout signatures, each over (view, signer's high-QC view): distinct messages per record,")
print("which a Dovetail statement allows.  TC = one aggregate + 8 B per signer + the highest QC (a second aggregate).")
for n in (100, 1000, 10_000):
    q = q_of(n)
    for ps in (65,):
        tc = dt(ps,q)[0] + 8*q + ceil(n/8) + dt(ps,q)[0] + ceil(n/8)
        raw = q*(SIG[ps]+8) + q*SIG[ps]
        print(f"  n={n:>6} ML-DSA-{ps}: TC {fmt(tc)} per validator (list form {fmt(raw)}); timeouts all-to-all cost each validator {fmt((n-1)*(SIG[ps]+VOTE_HDR))} in that view")

# ----------------------------------------------------------------------------------------------
print()
print("== 6. A cut over many classical instances: one aggregate for every instance's quorum ==")
print("m instances of n_i validators (n_i = 3f_i+1), each signs its head with 2f_i+1 ML-DSA-44 signatures.")
print("lists = what a verifier of all m heads downloads without aggregation; cut = Dovetail proofs + 80 B per head + bitmaps.")
print(f"{'m':>6} {'n_i':>5} {'validators':>10} {'sigs':>8} | {'lists':>10} {'cut':>10} {'ratio':>7} | {'prove s (parallel)':>18} {'prove s (sum)':>13} {'verify s, 1 thread':>18} | {'key registry':>12}")
for m, ni in ((10,4),(100,4),(1000,4),(10,31),(100,31),(1000,31),(3000,31),(10,100),(100,100),(900,100),(3000,100),(100,1000)):
    q = q_of(ni); sigs = m*q
    b, p, v, tot = dt(44, sigs)
    cut = b + m*80 + m*ceil(ni/8)
    lists = m*(q*SIG[44] + ceil(ni/8) + 80)
    print(f"{m:>6} {ni:>5} {m*ni:>10,} {sigs:>8,} | {fmt(lists):>10} {fmt(cut):>10} {lists/cut:>6.1f}x | {p:>18.2f} {tot:>13.2f} {v:>18.3f} | {fmt(m*ni*PK[44]):>12}")
print("verify is for distinct keys with nothing cached; Dovetail s5.3 puts 67% of it in a per-distinct-key pass that a registry holder can precompute.")

# ----------------------------------------------------------------------------------------------
print()
print("== 7. Cross-instance atomic commit through one arbiter instance R (lock, resolve, apply) ==")
print("k participant instances of n_p validators, R of n_r validators, ML-DSA-65.  Receipt = 200 B leaf + Merkle path + head certificate.")
print("per-transaction evidence when one head certificate is shared by B transactions of the same block (depth-20 paths):")
for npart, nr, k, B in ((4,31,2,1),(31,31,2,1),(31,31,2,100),(100,100,2,1),(100,100,2,1000),(100,100,5,1000),(1000,1000,3,1000)):
    qp, qr = q_of(npart), q_of(nr)
    list_p = qp*SIG[65]; list_r = qr*SIG[65]
    agg_p = min(list_p, dt(65,qp)[0]); agg_r = min(list_r, dt(65,qr)[0])
    leaf = 200 + 20*PATH
    at_R_list = k*(leaf + list_p/B); at_R_agg = k*(leaf + agg_p/B)
    at_P_list = leaf + list_r/B;     at_P_agg = leaf + agg_r/B
    # all k participant heads folded into one proof by R's proposer (needs the raw votes of each head)
    joint = dt(65, k*qp)[0]
    print(f"  n_p={npart:>4} n_r={nr:>4} k={k} B={B:>4}: R checks {fmt(at_R_list)} (lists) / {fmt(at_R_agg)} (best of list or aggregate per head) per tx; "
          f"participant checks {fmt(at_P_list)} / {fmt(at_P_agg)}; joint proof of the k heads {fmt(joint)} against {fmt(k*list_p)}")
print("messages per transaction: each instance's own agreement (linear in its size) plus 2k+1 relays; no all-to-all across instances.")

# ----------------------------------------------------------------------------------------------
print()
print("== 8. Evidence of equivocation ==")
for n in (100, 1000, 10_000):
    q = q_of(n); f = (n-1)//3
    for ps in (65,):
        two_aggs = 2*(dt(ps,q)[0] + ceil(n/8)) + 2*200
        two_lists = 2*q*SIG[ps]
        one = 2*(SIG[ps]+200)
        print(f"  n={n:>6}: two conflicting aggregates convict >= {f+1} signers with {fmt(two_aggs)}; two lists {fmt(two_lists)}; one culprit from retained raw votes {fmt(one)}")

# ----------------------------------------------------------------------------------------------
print()
print("== 9. pqtr-mpc: signed round roots (report s9: 2 ML-DSA-65 root signatures per party per session, posted on chain) ==")
for n in (16, 100, 1000, 2000):
    per_round_list = n*(SIG[65]+36)
    b, p, v, tot = dt(65, n)
    per_round_agg = b + n*36
    print(f"  n={n:>5}: each validator downloads {fmt(2*per_round_list)} of root posts per session; with one aggregate per round {fmt(2*per_round_agg)} "
          f"({2*per_round_list/(2*per_round_agg):.1f}x); proving {p:.2f} s per round on the reference laptop")

# ----------------------------------------------------------------------------------------------
print()
print("== 10. One quorum of a very large set (every validator counted; epoch union of committees.md D2) ==")
print("votes ML-DSA-44; aggregators split the vote stream by key range; no recursion, so k proofs travel side by side.")
print(f"{'n':>9} {'q':>8} {'proofs':>6} {'certificate':>11} {'raw list':>10} {'ratio':>7} {'aggregator in (each)':>20} {'prove s each':>12} {'verify s 1 thr':>14} {'keys':>9}")
for n in (10_000, 65_536, 100_000, 300_000, 1_000_000):
    q = q_of(n); k, N = batch(q); b, p, v, tot = dt(44, q)
    cert = b + ceil(n/8)
    print(f"{n:>9,} {q:>8,} {k:>6} {fmt(cert):>11} {fmt(q*SIG[44]):>10} {q*SIG[44]/cert:>6.0f}x {fmt(min(q,N)*(SIG[44]+VOTE_HDR)):>20} {p:>12.2f} {v:>14.2f} {fmt(n*PK[44]):>9}")

# ----------------------------------------------------------------------------------------------
print()
print("== 11. C1 v2 dealing checks: what a succinct proof could and could not move (HYPOTHESIS, no code exists) ==")
n, deal = 2000, 667
PER_SHARE, PER_DEALING = 0.0294, 0.0482      # s: apply the challenge matrix to one share; expand the challenge once per dealing (pqtr-c1-v2 s4.2)
native = deal*(PER_SHARE+PER_DEALING)
print(f"  measured (pqtr-c1-v2 s4.2): {deal} Prep dealings x ({PER_SHARE*1e3:.1f} + {PER_DEALING*1e3:.1f}) ms = {native:.0f} CPU-s per validator per pool at n = {n}; "
      f"network-wide {n*native:,.0f} CPU-s; dealers spend {deal*12.1:,.0f} CPU-s.")
print("  the check applies a hash-derived 384 x 8192 matrix to the verifier's OWN secret share (crates/pqtr-c1/src/v3s.rs, verify_share):")
print("  it is not a public check, so a third-party aggregator cannot prove it for others.  Only the dealer could prove 'all n shares are consistent'.")
print("  ratio transfer (weak): Aerie proves at 8x and Dovetail at 22-33x the native one-thread cost of the checks they replace.")
for ratio in (8, 22, 33):
    per = ratio*n*PER_SHARE
    print(f"    at {ratio:>2}x of the n share checks ({n} x {PER_SHARE*1e3:.1f} ms = {n*PER_SHARE:.0f} CPU-s): {per:,.0f} CPU-s per dealing, "
          f"{deal*per:,.0f} CPU-s per pool over all dealers, against {n*native:,.0f} CPU-s of checking it would replace")
print(f"  bytes: {deal} dealers x 2 V3S proofs x 384 x {deal} x 8 B = {fmt(deal*2*384*deal*8)} of projection polynomials per validator per pool;")
print(f"  {deal} succinct proofs at 110 kB = {fmt(deal*110e3)} ({deal*2*384*deal*8/(deal*110e3):.0f}x).  Bytes, not CPU, is what such a proof would change.")

# ----------------------------------------------------------------------------------------------
print()
print("== 12. Proving hardware ==")
print(f"  one thread, 32,768 ML-DSA-44: {DT_1T_PROVE_32768_44} s = {DT_1T_PROVE_32768_44/32768*1e6:.0f} us per signature (Dovetail Table 7); 18 threads: 8.4x faster.")
print(f"  leanVM on an 8 GB fanless M2 Air: 1,500 leanXMSS signatures in {LEANVM_M2AIR_1500} s (5 leaves + merge), 250 per ~1 s leaf.")
mp = os.path.join(os.path.dirname(os.path.abspath(__file__)), "demo", "measured.json")
if os.path.exists(mp):
    M = json.load(open(mp))
    print("  measured in this lane (demo/measured.json):")
    for r in M.get("runs", []):
        print(f"    {r['host']:<28} threads={r['threads']:<3} ML-DSA-{r['set']} N={r['records']:<6} prove {r['prove_s']:.3f} s  verify {r['verify_s']*1e3:.1f} ms  proof {r['proof_bytes']:,} B  ({r.get('note','')})")
else:
    print("  (no demo/measured.json yet)")

# ----------------------------------------------------------------------------------------------
print()
print("== 13. Architecture B's item stream: one authorization signature per item, aggregated per cut ==")
print("each item is 72 B (architectures.md s2.1) plus an authorizing signature by its instance's submitter.")
for rate in (100, 1000, 10_000, 27_000):
    ots = rate*(72+WOTS); ml = rate*(72+SIG[44])
    N = max(DT_MIN, 1 << (rate-1).bit_length()); N = min(N, DT_MAX)
    b, p, v, nat, mem = DOVETAIL[44][N]
    agg = rate*72 + b*rate/N
    print(f"  {rate:>6} items/s: base validator inbound {8*ots/1e6:6.1f} Mbit/s (OTS), {8*ml/1e6:6.1f} Mbit/s (ML-DSA-44 lists), "
          f"{8*agg/1e6:5.2f} Mbit/s (72 B + one {N}-record aggregate per second); proposer proves {p:.2f} s per second of items on the reference laptop")
print("  27,000 signatures per second is the reference laptop's whole proving rate (Dovetail abstract).")

print()
print("== 14. Following an instance through membership changes (no recursion: one hand-off certificate per change) ==")
for n in (31, 100, 1000, 10_000):
    q = q_of(n)
    for changes in (10, 100):
        lst = changes*(q*SIG[65] + 0.1*n*PK[65]); agg = changes*(min(q*SIG[65], dt(65,q)[0]) + 0.1*n*PK[65])
        print(f"  n={n:>6}, {changes:>3} hand-offs, 10% of keys replaced each time: lists {fmt(lst)}, aggregates {fmt(agg)}; initial key list {fmt(n*PK[65])}")
