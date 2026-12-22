#!/usr/bin/env python3
"""Arithmetic behind docs/design/integration.md.
Run: python3 -I integration_costs.py > integration_costs.out

A model with named constants, not a measurement. Nothing here was run on any chain.
Every constant names its source; "GUESS" marks the ones I chose.
"""
from math import ceil
import hashlib

# ---------------- constants ----------------
H = 32
SEED = 64                 # B, pqtr-sched Release.seed (crates/pqtr-sched/src/schedule.rs)
# one-time hash signatures
VEC_WOTS_SIG = 849        # B, Blueshift Vector README: DKKW25 target-sum Winternitz over Keccak-256
VEC_WOTS_KEY = 41         # B, same
VEC_WOTS_CU = 38_700      # CU, same: one signer's Verify + Advance (with a Withdraw), Mollusk
WOTS_STEPS = 152          # chain steps a verifier walks (solana-winternitz 0.4 README via the qsag literature watch)
ATT_OUT = ceil(96_000 / 67)   # B, pqois attestation for an outside verifier incl. key and Merkle path (participant_trust_costs.py)
PATH_B = 10 * H           # B, Merkle path from a one-time key to an authority's per-epoch root, 1,024 leaves (GUESS)
QUASI_SHARE = 2 * 16      # B, one-byte QOTS share: two chain values of kappa = 128 bits (arXiv 2612.06526 s3)
QUASI_STEPS = 255         # hash iterations per one-byte share (same)
CUT_PATH = 20 * H         # B, path in a cut over 10^6 items (participant_trust_costs.py)
MLDSA44 = 2420 + 1312     # B, signature + key (FIPS 204); SIMD-0759 typed signer is 3,734 B with 2 more bytes
SIMD0759_SIGNER = 3734
MLDSA44_CU = 262_000      # CU, in-program verification, Vector PR #34
DOVETAIL_256 = 106_269    # B, Dovetail proof for 256 ML-DSA-44 signatures (paper Table 6)
DOVETAIL_256_VERIFY_S = 0.0236
LEANSPHINCS = 6772        # B, EIP-8141 open PR 12932 (40-byte keys)
LEANSPHINCS_GAS = 23_500
FRAME_PROOF_BYTE_GAS = 48 # gas per proof byte for built-in verifiers (pq.ethereum.org brief, 19 Dec draft)
PCD_PROOF = 157_900       # B, hash-based recursive proof (participant-trust V5)
STARKRAFT = (109_000, 30, 820_000)   # bytes, v1 transactions, CU each (Blueshift STARKraft README via the qsag literature watch)

# Solana
SOL_TX = {"v1 now": 4096, "Jan 2027 (SIMD-0742)": 8192, "Feb 2027 (SIMD-0784 draft)": 12288}
SOL_OVERHEAD_ED = 300     # B, GUESS: Ed25519 fee payer signature, header, ~6 account keys, instruction framing
SOL_OVERHEAD_PQ = SIMD0759_SIGNER + 240   # B, one ML-DSA-44 fee payer + the same framing
SOL_CU_TX = 1_400_000
SOL_HASH_CU = 200         # CU, GUESS: one short keccak/sha256 syscall (~113 CU per the qsag literature watch) plus loop bookkeeping
SOL_RENT_PER_BYTE = 6960  # lamports, two years of rent exemption per byte (RECALL), plus 128 B account header

# Ethereum L1
ETH_BASE = 21_000
ETH_CD_STD = 16           # gas per non-zero calldata byte (EIP-2028)
ETH_FLOOR_NOW = 40        # gas per non-zero byte, EIP-7623 floor (10 per token, 4 tokens)
ETH_FLOOR_GLAM = 64       # gas per byte, EIP-7976, scheduled for Glamsterdam (mainnet target 26 Jan 2027)
ETH_HASH_GAS = 150        # gas, GUESS: one keccak256 of <= 96 B in a Yul loop incl. memory and stack work (opcode itself 36-48)
ETH_SLOT_NOW = 22_100     # gas, new storage slot today (20,000 + 2,100 cold)
ETH_SLOT_GLAM = 5_000 + 64 * 1530   # gas, EIP-8037: 64 state bytes at 1,530 gas each plus ~5,000 regular
ETH_XFER = 45_000         # gas, GUESS: one ERC-20 transfer out plus slot clear and event
ETH_TX_CAP = 16_777_216   # EIP-7825

# Bitcoin
BTC_OPS_LIMIT = 201       # non-push opcodes per P2WSH script, executed or not (consensus)
BTC_P2WSH_STD_SCRIPT = 3600
BTC_P2WSH_STD_ITEMS = 100
BTC_SIG = 73

POLICIES = [("one notary", 1, 1), ("web of trust 3 of 4", 3, 4), ("group 5 of 7", 5, 7),
            ("committee 17 of 24", 17, 24), ("quorum 67 of 100", 67, 100), ("assembly 137 of 171", 137, 171)]

def fmt(b):
    for u, s in ((1e6, 'MB'), (1e3, 'kB')):
        if b >= u: return f"{b/u:.2f} {s}"
    return f"{b:.0f} B"

def g(x):
    return f"{x/1e6:.2f}M" if x >= 1e6 else f"{x/1e3:.0f}k"

# ---------------- 1. what a pqois fact weighs ----------------
print("== 1. One pqois fact, by format (bytes presented to the foreign chain; hash calls it must make) ==")
print("   P = lane outcome as released seeds; S = list of one-time signatures over a 32-byte digest;")
print("   Q = deterministic-QUASI shares over a 32-byte digest (n >= 70 only); C = Merkle path under a cut already verified once")
fact = {}
for name, t, m in POLICIES:
    p_b, p_h = t * SEED + ceil(m / 8), t
    s_b, s_h = t * (VEC_WOTS_SIG + VEC_WOTS_KEY + PATH_B), t * (WOTS_STEPS + 10)
    s2_b = t * ATT_OUT
    q = (t * QUASI_SHARE + ceil(m / 8), t * QUASI_STEPS) if m >= 70 else None
    fact[name] = (p_b, p_h, s_b, s_h, s2_b, q)
    qs = f"Q {fmt(q[0])}, {q[1]} hashes" if q else "Q n/a"
    print(f"  {name:22s} P {fmt(p_b):>8s}, {p_h} hashes | S {fmt(s_b):>9s} ({fmt(s2_b)} in the pqois model), {s_h} hashes | {qs} | C {CUT_PATH} B, 20 hashes")
print(f"  lock-side storage for P: 2 outcomes x m x 32 B of seed hashes: " + ", ".join(f"m={m}: {fmt(2*m*H)}" for _, _, m in POLICIES))

# ---------------- 2. Solana ----------------
print()
print("== 2. Solana: transactions needed (bytes and compute), by transaction limit and fee payer ==")
def sol(bytes_, cu):
    out = []
    for label, lim in SOL_TX.items():
        for fp, ov in (("Ed25519 payer", SOL_OVERHEAD_ED), ("ML-DSA-44 payer", SOL_OVERHEAD_PQ)):
            room = lim - ov
            if room < 200:
                out.append(f"{label}/{fp}: no room"); continue
            n = max(ceil(bytes_ / room), ceil(cu / SOL_CU_TX))
            out.append(f"{label}/{fp}: {n}")
    return "; ".join(out)
for name, t, m in POLICIES:
    p_b, p_h, s_b, s_h, s2_b, q = fact[name]
    print(f"  {name}")
    print(f"    P claim  {fmt(p_b):>9s}, ~{g(p_h * SOL_HASH_CU)} CU -> {sol(p_b, p_h * SOL_HASH_CU)}")
    print(f"    S list   {fmt(s_b):>9s}, ~{g(t * VEC_WOTS_CU)} CU -> {sol(s_b, t * VEC_WOTS_CU)}")
    if q:
        print(f"    Q shares {fmt(q[0]):>9s}, ~{g(q[1] * SOL_HASH_CU)} CU -> {sol(q[0], q[1] * SOL_HASH_CU)}")
    lock = 2 * m * H + 200
    print(f"    P lock account {fmt(lock)}: rent-exempt deposit {(lock + 128) * SOL_RENT_PER_BYTE / 1e9:.4f} SOL, returned at close")
k = 3
print(f"  k native ML-DSA-44 signers in one v2 transaction: " + ", ".join(
    f"{k_}: {k_ * SIMD0759_SIGNER} B" + (" (fits 8,192)" if k_ * SIMD0759_SIGNER + 240 <= 8192 else " (fits 12,288)" if k_ * SIMD0759_SIGNER + 240 <= 12288 else " (does not fit)")
    for k_ in (1, 2, 3, 4)))
print(f"  k ML-DSA-44 signatures verified in a program: {MLDSA44_CU} CU each; 5 fit one transaction's compute, and {fmt(5 * MLDSA44)} of bytes do not fit 12,288")
sb, stx, scu = STARKRAFT
print(f"  reference for any proof-carrying format: STARKraft {fmt(sb)} proof, {stx} transactions, {g(stx * scu)} CU in total")
print(f"  Dovetail at 256 signatures: {fmt(DOVETAIL_256)} = {ceil(DOVETAIL_256 / (4096 - SOL_OVERHEAD_ED))} v1 transactions of upload alone; native verify {DOVETAIL_256_VERIFY_S * 1e3:.1f} ms on one M5 Max thread, no syscall covers its ring arithmetic")

# ---------------- 3. Ethereum L1 ----------------
print()
print("== 3. Ethereum L1: gas per presentation, before and after Glamsterdam (EIP-7976 floor, EIP-8037 state gas) ==")
def eth(bytes_, hashes, extra_exec=ETH_XFER, new_slots=0):
    ex = hashes * ETH_HASH_GAS + extra_exec
    now = ETH_BASE + max(ETH_CD_STD * bytes_ + ex + new_slots * ETH_SLOT_NOW, ETH_FLOOR_NOW * bytes_)
    glam = ETH_BASE + max(ETH_CD_STD * bytes_ + ex, ETH_FLOOR_GLAM * bytes_) + new_slots * ETH_SLOT_GLAM
    return now, glam
print(f"  lock (one new slot holding a digest of the terms, token pulled in): now {g(eth(300, 2, 60_000, 1)[0])}, after {g(eth(300, 2, 60_000, 1)[1])}")
for name, t, m in POLICIES:
    p_b, p_h, s_b, s_h, s2_b, q = fact[name]
    # a P claim re-supplies the m seed hashes of its branch in calldata (the lock stored only a digest)
    pb = p_b + m * H + 200
    a, b = eth(pb, p_h + m // 2 + 2)
    c, d = eth(s_b + 200, s_h)
    line = f"  {name:22s} P claim {fmt(pb):>8s}: {g(a)} / {g(b)} | S list {fmt(s_b):>9s}: {g(c)} / {g(d)}"
    if q:
        e, f = eth(q[0] + m * H + 200, q[1])
        line += f" | Q {fmt(q[0] + m * H + 200)}: {g(e)} / {g(f)}"
    if d > ETH_TX_CAP: line += "  (S exceeds the 16.78M per-transaction cap)"
    print(line)
print(f"  one leanSPHINCS check in a Frame transaction: {LEANSPHINCS_GAS} + {FRAME_PROOF_BYTE_GAS} x {LEANSPHINCS} = {g(LEANSPHINCS_GAS + FRAME_PROOF_BYTE_GAS * LEANSPHINCS)} gas")
print(f"  one one-time signature checked in contract code after Glamsterdam: {g(max(ETH_CD_STD * (VEC_WOTS_SIG + VEC_WOTS_KEY + PATH_B) + (WOTS_STEPS + 10) * ETH_HASH_GAS, ETH_FLOOR_GLAM * (VEC_WOTS_SIG + VEC_WOTS_KEY + PATH_B)))} gas of data and hashing")
print(f"  one ML-DSA-44 signature as calldata after Glamsterdam: {g(ETH_FLOOR_GLAM * MLDSA44)} gas before any verification")
print(f"  a {fmt(PCD_PROOF)} recursive proof as calldata after Glamsterdam: {g(ETH_FLOOR_GLAM * PCD_PROOF)} gas before any verification (cap {g(ETH_TX_CAP)})")
print(f"  a {fmt(DOVETAIL_256)} Dovetail proof as calldata after Glamsterdam: {g(ETH_FLOOR_GLAM * DOVETAIL_256)} gas before any verification")
print("  optimistic route for an S list: post a 32-byte root and a bond (one slot), answer a challenge by opening one signature:")
one = eth(VEC_WOTS_SIG + VEC_WOTS_KEY + PATH_B + 7 * H + 100, WOTS_STEPS + 17, 10_000)
print(f"    unchallenged {g(eth(100, 1, 10_000, 1)[1])} gas; each opened signature {g(one[1])} gas; worst case 67 openings {g(67 * one[1])} gas, paid by the loser")

# ---------------- 4. Bitcoin ----------------
print()
print("== 4. Bitcoin: t-of-m SHA-256 preimages plus one beneficiary signature, in script ==")
def branch(m, t):
    """script bytes and non-push opcode count for one outcome branch"""
    size = m * (1 + 33 + 1) + (m - 1) * 2 + (1 if t <= 16 else 2) + 2 + 34 + 1
    ops = 2 + 4 * (m - 1) + 3
    return size, ops
def p2wsh(m, t, fallback=True):
    s, o = branch(m, t)
    size = 2 * s + 3                      # OP_IF claim OP_ELSE refund OP_ENDIF
    ops = 2 * o + 3
    if fallback:                          # a third way out for the maker after a relative timelock
        size += 3 + 4 + 1 + 34 + 1 + 2; ops += 2 + 3
    wit = t * (SEED + 1) + (m - t) * 1 + BTC_SIG + 2 + size + 3
    vb = ceil((wit + 4 * (41 + 43 + 10) + 2) / 4)
    return size, ops, wit, vb
for m, t in ((1, 1), (4, 3), (7, 5), (24, 17), (25, 17)):
    size, ops, wit, vb = p2wsh(m, t)
    ok = ops <= BTC_OPS_LIMIT and size <= BTC_P2WSH_STD_SCRIPT and m + 3 <= BTC_P2WSH_STD_ITEMS
    print(f"  P2WSH two outcomes + timelock exit, {t} of {m}: script {size} B, {ops} non-push opcodes, witness {wit} B, spend ~{vb} vB: {'fits' if ok else 'DOES NOT FIT (opcode limit 201)'}")
mmax = max(m for m in range(1, 200) if p2wsh(m, 1)[1] <= BTC_OPS_LIMIT)
print(f"  largest m in one P2WSH with both outcomes and the exit: {mmax}; with one outcome per output (no OP_IF): {max(m for m in range(1, 200) if branch(m, 1)[1] <= BTC_OPS_LIMIT)}")
for m, t in ((100, 67), (171, 137)):
    s, o = branch(m, t)
    wit = t * (SEED + 1) + (m - t) + 65 + s + 34 + 33
    print(f"  tapscript leaf per outcome, {t} of {m}: script {s} B, witness {wit} B, spend ~{ceil((wit + 4 * 94) / 4)} vB (no opcode limit; the output's key path is exposed to a quantum attacker)")

# a model of the script subset, to check the logic and the opcode count
def run_branch(preimages, hashes, t, sig_ok=True):
    """stack: sig, x_m .. x_1 (x_1 on top). Script: SHA256 <g1> EQUAL { SWAP SHA256 <gi> EQUAL ADD } <t> GREATERTHANOREQUAL VERIFY <pk> CHECKSIG"""
    stack = ["sig"] + list(reversed(preimages))
    ops = 0
    def sha(x): return hashlib.sha256(x).digest()
    x = stack.pop(); ops += 1                      # OP_SHA256
    acc = 1 if sha(x) == hashes[0] else 0; ops += 1   # OP_EQUAL
    stack.append(acc)
    for gi in hashes[1:]:
        a = stack.pop(); x = stack.pop(); stack.append(a); stack.append(x); ops += 1   # OP_SWAP
        x = stack.pop(); ops += 1                  # OP_SHA256
        b = 1 if sha(x) == gi else 0; ops += 1     # OP_EQUAL
        stack.append(stack.pop() + b); ops += 1    # OP_ADD
    ok = stack.pop() >= t; ops += 1                # OP_GREATERTHANOREQUAL
    ops += 1                                       # OP_VERIFY
    if not ok: return False, ops
    ops += 1                                       # OP_CHECKSIG
    return (stack.pop() == "sig") and sig_ok, ops
m, t = 7, 5
seeds = [bytes([i]) * SEED for i in range(m)]
gs = [hashlib.sha256(s).digest() for s in seeds]
full = [seeds[i] if i < t else b"" for i in range(m)]
short = [seeds[i] if i < t - 1 else b"" for i in range(m)]
wrong = [bytes([99]) * SEED] * m
r1, ops1 = run_branch(full, gs, t); r2, _ = run_branch(short, gs, t); r3, _ = run_branch(wrong, gs, t)
print(f"  script model, 5 of 7: accepts 5 seeds: {r1}; rejects 4: {not r2}; rejects wrong seeds: {not r3}; non-push opcodes executed {ops1} (formula {branch(m, t)[1]})")

# ---------------- 5. roomy targets ----------------
print()
print("== 5. Sui (128 KB per transaction, 16 KB per pure argument) and Cardano (16,384 B per transaction) ==")
for name, t, m in POLICIES:
    p_b, p_h, s_b, s_h, s2_b, q = fact[name]
    print(f"  {name:22s} P {fmt(p_b):>8s}: Sui 1 tx, Cardano {'1 tx' if p_b < 14_000 else 'no'} | S {fmt(s_b):>9s}: Sui {'1 tx, ' + str(ceil(s_b / 16_000)) + ' arguments' if s_b < 120_000 else str(ceil(s_b / 120_000)) + ' txs'}, Cardano {'1 tx' if s_b < 14_000 else 'no (' + str(ceil(s_b / 14_000)) + ' txs with a staging datum)'}")
print(f"  a Sui native multisig of ML-DSA-65 keys: 5,262 B per signer serialized; 3 of 4: ~{fmt(4 * 1952 + 3 * 3309)}; 7 of 10: ~{fmt(10 * 1952 + 7 * 3309)}; limit 10 members")
