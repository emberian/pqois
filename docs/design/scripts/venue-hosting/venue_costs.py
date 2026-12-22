"""Per-batch cost of hosting the sealed-bid batch venue on existing chains.

A model with named constants, not a measurement. Every constant carries its
source tag; see docs/design/venue-hosting.md for the reading.
n = 100 validators, f = 33, 256 price levels, field 2^13-1, owner-clamp
tie rule, bisection search (function-release REPORT section 0 and numbers.out).
"""

N = 100
BATCHES = (100, 1000)

# --- order formats: public bytes per order ---------------------------------
CELL = 686  # WOTS+C cell overhead incl. reservation [READ pqtr-tickets.md, measured table]
FORMATS = {
    # owner-dealt Shamir shares under ML-KEM-768 wraps [RAN numbers.out section 2]
    "F1 public shares": 278_000 + CELL,
    # shared-matrix wraps [RAN numbers.out section 2, INFERRED design]
    "F2 shared-matrix": 187_800 + CELL,
    # shares delivered point to point; 32 B per member public + ~160 B header
    # [INFERRED transfer of ef-mempool-a private variant, not designed for frel]
    "F3 private delivery": 32 * N + 160 + CELL,
    # mask tickets: L - rho and masked bits, ~100 B [INFERRED frel REPORT section 7, not built]
    "F4 mask tickets": 100 + CELL,
}
# validator posts per validator per batch, owner clamps, bisection [RAN numbers.out section 3]
POSTS_PER_VALIDATOR = {100: 2_700, 1000: 26_100}
FILL_BYTES = 2          # one padded 13-bit fill per order, rounded up [INFERRED]
ATTEST_Q = 2_200        # QUASI 67-of-100 attestation [RAN integration_costs.out via integration.md 3.2]

# --- prices, 2026-12-22 ~04:00 UTC ------------------------------------------
ETH, SOL, TIA, SUI = 1506.41, 58.08, 0.231115, 0.561667   # [RAN coingecko simple/price]
GWEI = 0.077 + 0.007     # median base fee + median p50 tip over 1,024 blocks [RAN eth_feeHistory]
BLOB_GAS_PRICE_WEI = 4_474_567   # median base fee per blob gas, same window [RAN]
BLOB_USABLE = 126_976    # 4096 field elements x 31 B [INFERRED; 131,072 raw]
CALLDATA_FLOOR = {"today": 40, "Glamsterdam": 64}  # gas/byte [READ via integration.md: EIP-7623, EIP-7976]
TIA_PER_BYTE = 0.0372e-6  # utia/byte on 130-160 kB PayForBlobs, 0.004 utia/gas [RAN celestia txs/block]
EIGENDA_ETH_PER_GB = 0.015  # docs' initial on-demand example price [SNIPPET docs.eigencloud.xyz payments]
SOL_TX_FEE = 5_000e-9    # SOL per signature, base fee only [RECALL]
SOL_TX_PAYLOAD = {"4 KB (now)": 3_800, "8 KB (Jan 2027)": 7_900}  # usable bytes [INFERRED from READ limits]
SOL_RENT_PER_BYTE = 6_960e-9  # SOL, rent-exempt deposit per byte, refundable [RECALL]
SUI_STORAGE_PER_BYTE = 76 * 100e-9   # 76 MIST/unit [RECALL] x 100 units/byte [READ docs.sui.io gas-pricing]
SUI_TX = 0.003           # SUI per small transaction [RECALL]
SUI_TX_MAX = 128_000     # [SNIPPET via integration.md]
Q_GAS = 2_700_000        # QUASI 67-of-100 on Ethereum [RAN integration_costs.out via integration.md]
Q_CU_TXS = 3             # QUASI on Solana: 3 transactions [same]
VALIDATOR_MONTH = (300.0, 1_000.0)  # USD per validator per month, hosted [INFERRED]
BATCH_INTERVAL_S = 30


def usd_eth_gas(gas, gwei=GWEI):
    return gas * gwei * 1e-9 * ETH


def per_batch(fmt, b):
    return FORMATS[fmt] * b


def row(label, vals):
    print(f"  {label:<44}" + "".join(f"{v:>16}" for v in vals))


def money(x):
    if x >= 1000:
        return f"${x:,.0f}"
    if x >= 1:
        return f"${x:,.2f}"
    return f"${x:.4f}"


print("1. Public bytes per batch by order format (orders only)")
row("format", [f"B={b}" for b in BATCHES])
for fmt in FORMATS:
    row(fmt, [f"{per_batch(fmt, b)/1e6:.3f} MB" for b in BATCHES])
row("validator posts, all n (if published)", [f"{N*POSTS_PER_VALIDATOR[b]/1e6:.3f} MB" for b in BATCHES])
row("result: price + padded fills + Q attestation", [f"{(2+FILL_BYTES*b+ATTEST_Q)/1e3:.1f} kB" for b in BATCHES])

print("\n2. Price of one MB of public data, USD")
for k, fl in CALLDATA_FLOOR.items():
    print(f"  Ethereum calldata at floor {fl} gas/B ({k}): {money(usd_eth_gas(1e6*fl))}")
blob_usd = 131_072 * BLOB_GAS_PRICE_WEI * 1e-18 * ETH
print(f"  Ethereum blob: {money(blob_usd)} per blob, {money(blob_usd*1e6/BLOB_USABLE)} per MB")
print(f"  Celestia blob: {money(TIA_PER_BYTE*1e6*TIA)} per MB")
print(f"  EigenDA (docs example price): {money(EIGENDA_ETH_PER_GB*ETH/1e3)} per MB")
for k, p in SOL_TX_PAYLOAD.items():
    print(f"  Solana tx data, {k}: {money(1e6/p*SOL_TX_FEE*SOL)} per MB (base fee only, not stored in state)")
print(f"  Solana account state: {money(1e6*SOL_RENT_PER_BYTE*SOL)} per MB locked (refundable)")
print(f"  Sui object storage: {money(1e6*SUI_STORAGE_PER_BYTE*SUI)} per MB (99.99% rebated on deletion)")
print(f"  Sui pure-argument data: {money(1e6/SUI_TX_MAX*SUI_TX*SUI)} per MB (128 kB tx, computation only)")

print("\n3. Per-batch cost, USD, by host and format (orders + result; settlement separate)")
def eth_calldata(fmt, b, floor):
    gas = per_batch(fmt, b) * floor + Q_GAS + FILL_BYTES * b * floor
    return usd_eth_gas(gas), gas
def eth_blob(fmt, b):
    blobs = -(-per_batch(fmt, b) // BLOB_USABLE)
    return blobs * blob_usd + usd_eth_gas(Q_GAS + FILL_BYTES*b*64 + 100_000), blobs
def celestia(fmt, b):
    return per_batch(fmt, b) * TIA_PER_BYTE * TIA
def eth_root_plus_celestia(fmt, b):
    return celestia(fmt, b) + usd_eth_gas(Q_GAS + FILL_BYTES*b*64 + 60_000)
def solana(fmt, b, payload):
    txs = -(-per_batch(fmt, b) // payload) + Q_CU_TXS + 1
    return txs * SOL_TX_FEE * SOL, txs
def sui(fmt, b):
    txs = -(-per_batch(fmt, b) // SUI_TX_MAX) + 1
    return txs * SUI_TX * SUI, txs
def appchain():
    per_month = [N * v for v in VALIDATOR_MONTH]
    batches = 30 * 86_400 / BATCH_INTERVAL_S
    return [p / batches for p in per_month]

for fmt in ("F4 mask tickets", "F3 private delivery", "F1 public shares"):
    print(f"  -- {fmt}")
    for b in BATCHES:
        c40, g = eth_calldata(fmt, b, 40)
        c64, _ = eth_calldata(fmt, b, 64)
        bl, nb = eth_blob(fmt, b)
        s4, t4 = solana(fmt, b, SOL_TX_PAYLOAD["4 KB (now)"])
        su, ts = sui(fmt, b)
        print(f"     B={b:<5} ETH calldata {money(c40)} / {money(c64)} ({g/1e6:.1f} Mgas, {g/60e6:.2f} blocks)"
              f" | ETH blobs {money(bl)} ({nb} blobs, {nb/21:.1f} blocks at 21 max)"
              f" | ETH root + Celestia {money(eth_root_plus_celestia(fmt, b))}"
              f" | Celestia only {money(celestia(fmt, b))}"
              f" | Solana {money(s4)} ({t4} tx)"
              f" | Sui args {money(su)} ({ts} tx)")
lo, hi = appchain()
print(f"  -- own CometBFT chain or pqois-lite, n={N}, one batch per {BATCH_INTERVAL_S} s:"
      f" {money(lo)}-{money(hi)} per batch of validator operation, any format, bytes not priced")

print("\n4. Settlement, per order, Ethereum L1 at the measured gas price")
for what, gas in (("deposit into escrow (one new slot)", 108_000), ("claim with Merkle path to fill root", 90_000)):
    print(f"  {what}: {gas:,} gas = {money(usd_eth_gas(gas))}")
print(f"  Solana claim: {money(SOL_TX_FEE*SOL)} per transaction (base fee)")

print("\n5. Release latency, rounds -> seconds [INFERRED]")
for name, per_round in (("off-chain committee, 0.2-0.5 s per broadcast round", (0.2, 0.5)),
                        ("CometBFT heights, 1-3 s per height", (1.0, 3.0))):
    for rounds, label in ((27, "bisection"), (9, "16-way")):
        print(f"  {name}, {label} ({rounds} rounds): {rounds*per_round[0]:.0f}-{rounds*per_round[1]:.0f} s")
