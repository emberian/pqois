#!/usr/bin/env python3
"""Arithmetic behind docs/design/participant-trust.md.
Run: python3 -I participant_trust_costs.py > participant_trust_costs.out

A model with named constants, not a measurement. Constants shared with costs.py keep its values.
"""
from math import ceil

# ---- constants (source in comment) ----
HASH = 32            # B
WOTS = 952           # B, one-time hash signature (costs.py; Alpenglow v1.2 Table 13 via prior-art F s1.3)
WOTS_PK = 24         # B, pre-registered one-time key (same)
ATT_IN = WOTS + HASH # B, attestation inside a protocol where the verifier already tracks the signer's leaves (costs.py's signed COMMIT)
ATT_OUT = ceil(96_000 / 67)  # B, per signer for an OUTSIDE verifier incl. key and Merkle path: landscape index s0.1 "96 KB for an outside verifier" at n=100, 67 signers
MLDSA65 = 3309       # B, FIPS 204 signature (costs.py)
MLKEM_CT = 1088      # B, FIPS 203 ML-KEM-768 ciphertext
A_WRAP = 1088 + 48   # B per named authority, construction A (L13 s1.2)
SEED_REL = 64        # B, construction A release
TMLKEM_ATOM = 1136   # B, one jointly held ML-KEM atom (L13 s2.1 table, column B, 1 leaf)
TSKE_CT = 2800       # B, pqtr-tske ciphertext (variables.md H2)
APRIME_28 = 166 + 1088 * 28   # B, dealer-sampled slot keys, k=28 (NR s8.3)
SEAL_ITEM_CSV = 3 * HASH      # B, nullifier + authorization tag + successor digest (Compact Shielded CSV, one input)
SEAL_ITEM_B = 72              # B, architectures.md s2.1 base item
PCD_PROOF = 157_900  # B, constant-size hash-based recursive proof, PCC's Plonky2 instantiation (arXiv 2611.27250 abstract), "nominal" 128-bit
PCD_STEP_S = 1.03    # s per recursion step on a desktop CPU, same source
STEP_RECORD = 200    # B, GUESS: cell id, seq, old/new commitment, effects digest, policy digest, lane binding
MAC_CAVEAT = 32      # B per caveat, GUESS for a macaroon-style HMAC chain (birgisson2014: chained HMACs)
DELEG_BODY = 120     # B, GUESS: delegate key commitment, caveats digest, expiry era, budget
MERKLE_PATH_1M = 20 * HASH   # B, path in a cut over 10^6 items

def fmt(b):
    for u, s in ((1e9, 'GB'), (1e6, 'MB'), (1e3, 'kB')):
        if b >= u: return f"{b/u:.2f} {s}"
    return f"{b:.0f} B"

print("== 1. One step of a holder-kept cell: what the witnesses keep, what the holder carries ==")
print(f"witness-side item per step: {SEAL_ITEM_CSV} B (unlinkable, CSV-style) or {SEAL_ITEM_B} B + one holder signature {WOTS+WOTS_PK} B (admit-once with authorization)")
rows = [
    # name, signers needed, total witnesses, shared cut cert?
    ("self only (no witness)",                 0,   0, False),
    ("one notary",                             1,   1, False),
    ("web of trust, 3 of 4 independent",       3,   4, False),
    ("notaries, 2 of 3 independent",           2,   3, False),
    ("small group k=7 (n-f = 5 sign)",         5,   7, False),
    ("assembly g=30 (n-f = 21 sign)",         21,  30, True),
    ("large quorum n=100 (n-f = 67 sign)",    67, 100, True),
]
for name, t, m, shared in rows:
    receipt_out = t * ATT_OUT
    if shared:
        note = f"or one cut certificate {fmt(receipt_out)} shared by every item in the cut + {MERKLE_PATH_1M} B path"
    else:
        note = "per step"
    print(f"  {name:40s} receipt for an outside verifier {fmt(receipt_out):>10s} ({note}); witness copies of the item: {m}")
print(f"  {'legacy institution, one ML-DSA-65 sig':40s} receipt {fmt(MLDSA65 + 1952):>10s} (signature + public key 1,952 B)")

print()
print("== 2. Provenance handed to a receiver: carried history against one recursive proof ==")
for t, label in ((1, "one notary"), (3, "3 of 4"), (5, "group of 7")):
    per = STEP_RECORD + t * ATT_OUT
    cross = ceil(PCD_PROOF / per)
    print(f"  {label:12s}: {fmt(per)} per step of history; equals one {fmt(PCD_PROOF)} recursive proof at {cross} steps")
for L in (10, 100, 1000, 10000):
    print(f"  history of {L:>5d} steps under 3 of 4: {fmt(L * (STEP_RECORD + 3 * ATT_OUT))} carried; prover time to fold it step by step at {PCD_STEP_S} s/step: {L * PCD_STEP_S / 60:.1f} min")

print()
print("== 3. Sealing to a participant-chosen policy (construction A: one wrap per named authority) ==")
for m in (1, 3, 5, 7, 30, 100):
    print(f"  {m:>3d} individually keyed authorities: {fmt(m * A_WRAP)}; with recipient release +{MLKEM_CT} B = {fmt(m * A_WRAP + MLKEM_CT)}")
print(f"  a large quorum presenting ONE jointly held atom: {fmt(TMLKEM_ATOM)} (threshold ML-KEM) or {fmt(TSKE_CT)} (TSKE)")
print(f"  a population, by dealer-sampled slot keys (k=28): {fmt(APRIME_28)}")
mix = 5 * A_WRAP + TMLKEM_ATOM
print(f"  AND(3 of 5 guardians, one large-quorum atom): {fmt(mix)}; release: {3 * SEED_REL} B from guardians + the quorum's release")

print()
print("== 4. Cross-trust swap of two cells through one resolution lane ==")
for (ta, tb, tr, label) in ((3, 1, 1, "3-of-4 web  x  one notary, arbiter = one notary"),
                            (3, 5, 5, "3-of-4 web  x  group of 7, arbiter = group of 7"),
                            (3, 1, 67, "3-of-4 web  x  one notary, arbiter = quorum of 100")):
    lock_a = STEP_RECORD + WOTS + WOTS_PK + ta * ATT_OUT
    lock_b = STEP_RECORD + WOTS + WOTS_PK + tb * ATT_OUT
    founding = STEP_RECORD + 2 * HASH
    arb_in = founding + 2 * HASH + (ta + tb) * ATT_OUT      # arbiter checks both lock attestations
    resolve = tr * ATT_OUT if tr < 21 else MERKLE_PATH_1M   # large arbiter: amortised cut certificate
    total = lock_a + lock_b + arb_in + resolve
    print(f"  {label}: lock A {fmt(lock_a)}, lock B {fmt(lock_b)}, arbiter input {fmt(arb_in)}, resolution evidence {fmt(resolve)}{' (+ shared cut certificate)' if tr >= 21 else ''}; total {fmt(total)}")
print(f"  what the arbiter stores per swap: founding digest + 2 lock digests + outcome = {HASH * 3 + 1} B")

print()
print("== 5. Delegation to an agent ==")
for d in (1, 2, 4, 8):
    mac = HASH + d * MAC_CAVEAT
    sig = d * (WOTS + WOTS_PK + DELEG_BODY)
    print(f"  depth {d}: HMAC-chain capability {fmt(mac)} (only the target cell's holder can check); signed chain {fmt(sig)} (anyone can check); recursive credential {fmt(PCD_PROOF)} (anyone, chain hidden)")
for n in (100, 10_000, 1_000_000):
    print(f"  hash-chain allowance of {n:>9,d} calls: {HASH} B committed, {HASH} B revealed per call; issuer computes {n:,d} hashes once")

print()
print("== 6. Backup of the holder's own state ==")
for size in (4_000, 100_000, 10_000_000):
    print(f"  state {fmt(size):>9s}: 5 chosen custodians {fmt(5*size)}; 26 sampled (any-trust at 1/3 corrupt, 2^-40) {fmt(26*size)}; receipts {fmt(5*ATT_OUT)} / {fmt(26*ATT_OUT)}")

print()
print("== 7. A threshold t of m over independent authorities: what it tolerates ==")
print("uniqueness: two conflicting quorums share 2t-m members, so it survives 2t-m-1 colluding witnesses; progress survives m-t silent ones;")
print("sealing: secrecy survives t-1 colluding holders; release survives m-t silent ones")
for (t, m) in ((1, 1), (2, 3), (3, 4), (3, 5), (4, 5), (5, 7), (21, 30), (67, 100)):
    print(f"  {t:>2d} of {m:<3d}: uniqueness vs {max(2*t-m-1, 0):>2d} colluding{' (none: any shared witness can equivocate)' if 2*t-m-1 == 0 else ''}; progress vs {m-t:>2d} silent; secrecy vs {t-1:>2d} colluding")
