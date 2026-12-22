"""Core v3 arithmetic: per-height bytes, latencies, release-rule resiliences, fallback rosters.

Every number here is arithmetic on stated inputs; nothing is measured in this script.
Inputs and where they come from:
  ML-DSA-65 signature 3,309 B (FIPS 204).
  Dovetail aggregate, ML-DSA-65: 107,468 B at n = 100 and 109,261 B at 1,024 signatures;
    proving 0.64 s / 0.76 s on 4-16 cloud vCPUs (aggregation.md section 1.3, measured there).
  MAC-authenticated agreement message: 64 B on the wire, of which a 16 B tag
    (aggregation.md's guess for Generic Simplex; Vantage reports 16 B tags).
  Forget-IT: good case = leader PREPARE + VOTE-1 + VOTE-2 broadcasts; at most 9 broadcasts
    per correct party per view (Forget-IT Thm 3).
  Release share carried in a ratify message: 32 B (one slot seed per release rule; the packed
    pool's release vote is 144 B at n = 100 and 9 B at n = 2,000 per pqtr-mpc-pk).
Run: python3 -I core_v3_costs.py
"""

SIG = 3309
HDR = 64          # instance, epoch, height, chain digest, rule tag
SHARE = 32
MAC_MSG = 64
AGG = {100: 107_468, 1000: 109_261}
PROVE = {100: 0.64, 1000: 0.76}
DELTA = 0.05      # 50 ms, for the latency column only


def roster(n, f, c):
    assert n >= 3 * f + 2 * c + 1, (n, f, c)
    return n - f - c


def per_height(n, f, c, collectors=2):
    q = roster(n, f, c)
    ratify = SIG + HDR + SHARE
    it_good = 2 * (n - 1) * MAC_MSG          # vote-1, vote-2 in from every peer
    it_bad_view = 9 * (n - 1) * MAC_MSG       # Forget-IT worst case per view
    flat_in = (n - 1) * ratify                # every ratify to everyone
    agg_cert = AGG[n] + n // 8 + n * (8 + SHARE)   # proof + bitmap + per-signer fields
    coll_in = n * ratify                      # at the collector
    list_cert = q * (SIG + 8 + SHARE) + n // 8
    return dict(q=q, ratify=ratify, it_good=it_good, it_bad_view=it_bad_view,
                flat_in=flat_in, flat_total=it_good + flat_in,
                agg_cert=agg_cert, agg_total=it_good + agg_cert,
                agg_out=collectors * ratify, coll_in=coll_in, list_cert=list_cert)


def kb(x):
    return f"{x/1000:,.1f} kB" if x < 1e6 else f"{x/1e6:,.2f} MB"


print("== Per validator per height, payload excluded ==")
for n, f, c in ((100, 20, 19), (100, 33, 0), (1000, 200, 199), (1000, 333, 0)):
    r = per_height(n, f, c)
    print(f"n={n} f={f} c={c} q={r['q']}")
    print(f"  ratify message                {r['ratify']:,} B")
    print(f"  MAC'd agreement, good case    {kb(r['it_good'])} in")
    print(f"  MAC'd agreement, one bad view {kb(r['it_bad_view'])} in")
    print(f"  flat ratify (all-to-all)      {kb(r['flat_in'])} in and out; total in {kb(r['flat_total'])}")
    print(f"  collector: out {kb(r['agg_out'])}, cert in {kb(r['agg_cert'])}, total in {kb(r['agg_total'])}; collector in {kb(r['coll_in'])}")
    print(f"  list certificate for outsiders {kb(r['list_cert'])}; aggregate {kb(r['agg_cert'])}")

print()
print("== Latency (message delays; seconds at delta = 50 ms, cloud proving) ==")
for n in (100, 1000):
    P = PROVE[n]
    rows = [
        ("inner decide (Forget-IT / UAC good case)", 3, 0),
        ("R1 release on ratify, flat", 4, 0),
        ("R1 release on ratify, collector", 5, P),
        ("R2 release after certificate, flat", 5, 0),
        ("R2 release after certificate, collector", 6, P),
        ("Floor-IT core (5f-1) + ratify, flat", 3, 0),
    ]
    print(f"n={n}")
    for name, d, p in rows:
        print(f"  {name:45s} {d} delta{' + prove' if p else ''}  = {d*DELTA + p:.2f} s")
    print("  R3 = R2 + 2 Delta* (sender-chosen recovery horizon)")

print()
print("== Release rules at one roster: threshold k chosen by the sender ==")
print("t_S = 2k - n - 1 (one branch reaches k);  t_L = n - k (silent members tolerated);")
print("R1 kept by replica-only recovery when 2b < 2k - n - c + m (Orcaella Thm 3), m = 0 for an IT-core fork;")
print("R2 kept when b < k - c (Orcaella Lemma 6, synchronous recovery). Both columns are at least f: below f the core cannot fork.")
for n, f, c in ((100, 20, 19), (1000, 200, 199)):
    q = roster(n, f, c)
    print(f"n={n} f={f} c={c} q={q}")
    print("     k   t_S   t_L   R1 kept for b <=   R2 kept for b <=   secrecy before decision b <=")
    for k in sorted({q, (2 * n) // 3 + 1, (3 * n) // 4, (4 * n) // 5, n - f}):
        if k < q:
            continue
        tS = 2 * k - n - 1
        tL = n - k
        # below f the inner protocol cannot fork, so nothing needs recovering
        r1 = max(f, (2 * k - n - c - 1) // 2)   # largest b with 2b < 2k - n - c
        r2 = max(f, min(k - c - 1, tS))
        assert tS + 2 * tL == n - 1 or tS + 2 * tL <= n - 1
        print(f"  {k:4d} {tS:5d} {tL:5d} {r1:18d} {r2:18d} {k-1:20d}")

print()
print("== Fallback: count crashes as Byzantine ==")
print("   f    c   hybrid 3f+2c+1   fallback 3(f+c)+1   Floor-IT fallback 5(f+c)-1   Orcaella signed 5f+3c-1")
for f, c in ((1, 1), (10, 4), (20, 19), (25, 11), (200, 199), (250, 124)):
    print(f"{f:4d} {c:4d} {3*f+2*c+1:16d} {3*(f+c)+1:19d} {5*(f+c)-1:28d} {5*f+3*c-1:25d}")
print("Same n, crashes counted as Byzantine: f' = floor((n-1)/3), silent tolerated f' instead of f + c")
for n, f, c in ((100, 20, 19), (100, 25, 11), (1000, 200, 199), (1000, 250, 124)):
    fp = (n - 1) // 3
    print(f"  n={n} (f,c)=({f},{c}): hybrid silent {f+c}, Byzantine {f}; fallback silent {fp}, Byzantine {fp}")

print()
print("== Identities at the minimal hybrid roster n = 3f + 2c + 1 ==")
for f, c in ((1, 0), (1, 1), (20, 19), (7, 4)):
    n = 3 * f + 2 * c + 1
    q = n - f - c
    print(f"  f={f} c={c} n={n}: q={q}, (n+f+1)/2={(n+f+1)/2}, 2q-n={2*q-n}, q-f-c={q-f-c}, q-f={q-f}, q>2n/3: {3*q > 2*n}")
