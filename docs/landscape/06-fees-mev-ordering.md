# 06. Fees, MEV, and ordering markets (landscape sub-lane F)

Written 2026-12-21. Scope: how transactions are priced, admitted and ordered, and who profits.
Sealing itself (encrypted mempools, release timing) is covered by
`~/dev/dregg-winter-workshop/docs/papers/consensus-release/lanes/L16-landscape/report.md`
(called L16 below) and is cited here, not redone. The one fee requirement already recorded for pqois
is in `~/dev/pqois/docs/prior-art/report.md` §1 item 4 and §5.5: a fee envelope outside
the seal, pre-charged at ordering, with fee solvency as a chain-halting invariant.

Tags: `[READ x]` I read that text; `[READ abstract]` abstract only; `[SEARCH]` a search-result
excerpt I did not open; `[RECALL]` memory, unchecked; `[INFERRED]` my reasoning. Paths under `dl/`
are relative to `<scratch>`.

## 0. Answers in brief

1. **Pricing.** Five families exist: pay-as-bid auction (Bitcoin); a protocol-set base fee with a
   controller plus an optional tip (EIP-1559 and its descendants on Ethereum, Avalanche, Monad,
   NEAR, Tempo, Arc); a validator-quoted posted price per epoch (Sui); a governance-set fixed price,
   often in dollars (Hedera, Aptos's floor, XRPL's burned minimum); and no fee at all, with
   rationing by stake, proof of work or an application's prepayment (Tron, EOS, Nano, ICP).
2. **A controller is not a market when demand does not respond to it.** Ethereum's blob fee sat at
   its 1-wei floor in 24.8% of Dencun-era blocks and 48.9% of Pectra-era blocks, and the fix
   (EIP-7918, December 2025) was to tie the blob price to the execution base fee, after which that
   reserve set the price in most blocks (§1.2).
3. **More than one price dimension is well founded in theory and slow in practice.** The regret
   bound is O(1/sqrt(T)) and tight; EIP-7706 is Stagnant, EIP-7999 is a Draft in no scheduled
   fork, and what is actually scheduled (Glamsterdam) is separate metering for state creation
   and higher byte floors (§1.3).
4. **"Local fee markets" isolate the price of inclusion, not the cost of ingress.** On Solana the
   median fee stayed near $0.003 while the mean reached $0.37 to $0.41 in January 2025; in April
   2024 the failure was packets dropped before any scheduler saw a fee (§2).
5. **Admission without a visible bid already exists in production**: Hedera's throttles, Tron's
   staked energy, Plasma's sponsored transfers with a per-wallet daily cap, Sui's "n times the
   reference price buys n submissions", Tempo's payment lane. Anonymous rate-limit tokens (RLN,
   Privacy Pass) are deployed only off chain and are not post-quantum as deployed (§3).
6. **Who gets the fee decides which collusion pays.** Any mechanism that is truthful for users and
   proof against a proposer colluding with one user pays the proposer nothing (Chung and Shi,
   Theorem 1.4). Chains therefore burn, or pay someone other than the block's producer (§4, §5).
7. **Cryptography moves that boundary only a little.** With the allocation rule enforced by MPC a
   posted price with random selection is truthful and collusion-proof for one colluding user, and
   provably nothing is for two or more; proposer revenue stays zero (Shi, Chung, Wu) (§5).
8. **MEV is measured, concentrated, and largest where ordering is cheapest to buy or to race.**
   One builder made 53.7% of Ethereum's relay-delivered blocks on the day of writing; three
   bidders won 99.74% of Arbitrum's express-lane rounds; spam probing takes over half the gas on
   large rollups while paying under a tenth of the fees (§6).
9. **Every ordering market other than sealing relocates the rent; none removes it.** PBS sells it
   to builders, an express lane to one bidder, an order-flow auction to searchers, an MEV tax to
   the application, cancel priority to makers, a batch auction to nobody inside the batch but to
   whoever chooses the batch boundary (§7). Receive-order fairness turns it into a latency race
   and has no production deployment (§8).
10. **Post-quantum signatures make bytes the dominant cost.** An ML-DSA-44 signature plus public
    key is 3,732 bytes against 65 for ECDSA. At Glamsterdam's 64 gas per calldata byte the
    signature alone costs 7.4 times a whole transfer today. Any fee design for pqois needs a
    byte dimension, or aggregation, or signature omission (§9).

### 0.1 The cold question, answered directly

*"What are the known ways to price blockspace and decide order, who extracts value under each, and
which remain meaningful when transaction contents are sealed until ordering and validators hold no
staked token?"*

Everything in this table is `[INFERRED]` from the sections named.

| Way to price or order | Who extracts value | Still meaningful when contents are sealed until ordering? | Needs a staked native token? |
|---|---|---|---|
| Pay-as-bid for position (Bitcoin, priority gas auctions) §1.9, §6 | proposer; searchers who see contents | The bid can stay in a clear envelope, but nobody can value a position without seeing neighbours, so the bid carries only the sender's own urgency. Position auctions lose most of their content | No |
| Base fee with controller, burned or paid forward §1.1 | nobody, if burned; the fee recipient otherwise | Yes, unchanged. It prices declared resource limits, which must be in the clear envelope anyway (prior-art §5.5) | No. Burning needs something to burn; a stablecoin fee paid to operators works (Tempo, Arc) |
| Several base fees, one per resource §1.3 | as above | Yes, for resources declared outside the seal: bytes, a gas limit, a list of touched objects if that is declared. Not for resources only known after opening | No |
| Per-object ("local") congestion pricing §2 | proposer or burn | Only if the touched objects are declared outside the seal, which leaks what the transaction does (L16 §22, fourth observation: envelope metadata gives 23.7 times uniform guessing) | No |
| Posted price per epoch set by validators (Sui) §1.5 | validators as a group | Yes | Sui weights the quote by stake; any agreed weighting works |
| Fixed fee plus rate limit or throttle (Hedera, XRPL) §3 | nobody; rationing is by arrival | Yes. This is the closest existing analogue of a ticketed lane | No |
| Resource staking (Tron, EOS) §3 | holders who rent out capacity | Yes | It stakes the chain's own token for capacity. Conflicts with "no token staking" unless the staked asset is external |
| Application or sponsor pays (ICP cycles, paymasters) §3 | nobody | Yes, if the sponsor's identity is in the clear envelope | No |
| Anonymous rate-limit tokens (RLN, Privacy Pass) §3 | the issuer, if issuance is priced | Yes, and it is the only family that also hides the payer. Deployed versions rest on pairings, RSA or discrete log | No |
| Proposer-builder separation, enshrined or not §7.1 | builders, then proposers through the bid | No. A builder that cannot read contents cannot build for value. It degenerates to "who packs ciphertexts" | No |
| Inclusion lists, multiple concurrent proposers §7.2, §7.4 | reduces what a single proposer can extract by exclusion | Yes, and more important under sealing: once contents are hidden, censorship by envelope (sender, lane, fee) is the remaining lever | No, but both assume several independent includers per slot |
| Express lane sold by auction (Timeboost) §7.6 | the lane holder; treasury takes the bid | Partly. A time advantage still has value for latency trades against outside prices; it does not need to read other transactions | No |
| Priority fee as an application-level MEV tax §7.5 | the application | Only if priority is a clear field and ordering honours it. Then the tax leaks the sender's valuation | No |
| Batch auction, uniform clearing price (CoW, Penumbra) §7.7 | nobody within a batch | Yes. Sealing to a batch boundary is the case L16 §22 lesson 1 says slot-keyed release fits | No |
| Cancel-first or maker-first rules (Hyperliquid, BAM maker lane) §7.8 | makers gain; takers of stale quotes lose | Only if the action type is declared outside the seal | No |
| Order-flow auction, private RPC §7.9 | searchers, with refunds to the originator | No. It works by showing contents to selected parties before ordering | No |
| Receive-order fairness §8 | whoever is fastest to a quorum of validators | Yes, on ciphertexts. It then prices latency only | No; needs n >= 4f+1 in the strongest protocols, which conflicts with n >= 3f+1 |

Three rows survive sealing with their meaning intact and need no staked token: a base fee on
declared resources, a fixed fee with rate-limited admission, and batch clearing. Two matter more
under sealing than without it: forced inclusion and several independent includers. The rest either
depend on someone reading contents before ordering, or on a clear field that leaks what the seal
hides.

---

## 1. Base-fee mechanisms

### 1.1 EIP-1559

**How it works.** Each block has a gas target of half its limit. A protocol base fee per gas rises
by at most one eighth when the parent block is full and falls by at most one eighth when it is
empty (`BASE_FEE_MAX_CHANGE_DENOMINATOR = 8`, `ELASTICITY_MULTIPLIER = 2`) `[READ dl/eips/eip-1559.md
lines 136-155]`. The base fee is burned; a separate priority fee goes to the block producer
`[RECALL; I checked only the constants in the EIP text]`. Status Final, live since 5 August 2021
`[READ abstract, arXiv 2106.01340]`.

**What is proved about it.**
- Roughgarden: EIP-1559 "satisfies the MMIC and OCA-proofness conditions, and is also
  dominant-strategy incentive compatible (DSIC) except when there is a sudden demand spike". A
  "tipless" variant is MMIC and DSIC, and OCA-proof except during a demand spike `[READ abstract,
  arXiv 2106.01340]`. MMIC: a myopic block producer cannot gain by deviating (for example by
  inserting fake transactions). OCA-proof: no off-chain agreement between producer and users beats
  the on-chain outcome for the group `[RECALL of the definitions]`.
- Leonardos, Monnot, Reijsbergen, Skoulakis, Piliouras: bounds on the update step that give global
  convergence by a Lyapunov argument; for larger steps "instability and even formal Li-Yorke chaos
  are possible" `[READ abstract, ~/paperbin/2021-leonardos-monnot-reijsbergen-eip1559-dynamical-analysis-2102.10567.txt]`.
- The burn is not decoration. Chung and Shi, Theorem 1.4: any mechanism that is truthful for users
  and proof against a producer colluding with one user "must always pay the miner nothing"
  `[READ dl/eprint-2021-1474.txt lines 365-369]`. See §5.

**Cost.** One integer per block header; no cryptography. Post-quantum status: not applicable.

**Pain (things that happened).** During demand spikes the base fee cannot move faster than 12.5% per
block, so the mechanism falls back to a first-price auction on tips; this is the regime where the
DSIC guarantee does not hold `[READ abstract, as above]`. The priority fee became the carrier of
MEV payments: from 2025-10-02 to 2026-10-01 gas priority fees were about 53,049 ETH against about
1,016,345 ETH of issuance, and in MEV-Boost blocks the builder, not the proposer, receives them
`[SEARCH zklabsresearch.com/research/2026/10/03/eth-value-capture-v2-en.html, errata 3]`.

**Strongest known version.** The single-resource theory is settled: an EIP-1559-style update is
within O(1/sqrt(T)) of the best fixed prices chosen with hindsight, and no implementable algorithm
does better `[READ abstract, ~/paperbin/2024-angeris-diamandis-moallemi-multidimensional-fees-optimal-2402.08661.txt]`.
Crapis, Moallemi and Wang give the optimal trade-off between tracking persistent demand shifts and
ignoring per-block noise, and use it to refine the EIP-1559 and EIP-4844 rules `[READ abstract,
~/paperbin/2023-crapis-moallemi-wang-optimal-dynamic-fees-2309.12735.txt]`. Deployed
refinements of exactly that trade-off: Monad's controller "increases more slowly and decreases more
quickly" than Ethereum's `[READ dl/monad-gas.txt, from docs.monad.xyz/developer-essentials/gas-pricing]`;
Arc replaces the per-block step with an exponentially weighted moving average of utilisation
`[READ dl/arc-fee.txt, from docs.arc.io/arc/concepts/stable-fee-design]`.

### 1.2 The blob fee market (EIP-4844, EIP-7691, EIP-7918)

**How it works.** A second resource (blob gas, 2^17 units per blob) has its own exponential
controller driven by excess usage over a target, with a minimum of 1 wei per unit
(`MIN_BASE_FEE_PER_BLOB_GAS = 1`) `[READ dl/eips/eip-4844.md lines 50-53]`. This is the only
multidimensional fee market that has run at scale.

**What went wrong.** `[READ dl/arxiv-2610.16588.txt abstract and Table 1; Ghasemlu, "Demand Under a
Mechanical Price", arXiv 2610.16588, data to 28 Sep 2026]`

| regime | target / max blobs | usage / target | blocks at 1-wei floor | fees (ETH) | USD per blob |
|---|---|---|---|---|---|
| Dencun (from 13 Mar 2024) | 3 / 6 | 0.84 | 24.8% | 4,704.4 | 1.95 |
| Pectra (from 7 May 2025) | 6 / 9 | 0.76 | 48.9% | 7.8 | 0.0036 |
| Fusaka (Dec 2025) | 6 / 9 | 0.85 | 0.0% | 11.9 | 0.18 |
| BPO1 | 10 / 15 | 0.47 | 0.0% | 0.6 | 0.0019 |
| BPO2 | 14 / 21 | 0.30 | 0.0% | 16.3 | 0.0045 |

- When Pectra doubled capacity "the blob fee fell from 0.82 mETH per blob (about $1.40) to its
  1-wei floor" and purchases rose 24% `[READ, same, abstract]`. Demand was inelastic, so the
  controller walked the price to the floor.
- EIP-7918 states the failure in its own motivation: when execution costs dominate, "the price
  signal is lost"; the controller "can therefore end up repeatedly lowering the blob base fee until
  it eventually settles at 1 wei"; "Whenever demand picks up, over an hour of near-full blocks is
  required to restore a market-clearing equilibrium fee, with the mechanism intermittently resorting
  to a first-price auction" `[READ dl/eips/eip-7918.md Motivation]`.
- The fix is a reserve price: the blob base fee may not fall while
  `BLOB_BASE_COST * base_fee_per_gas > GAS_PER_BLOB * base_fee_per_blob_gas`, with
  `BLOB_BASE_COST = 2^13`, a fixed 1/16 ratio to the execution base fee `[READ dl/eips/eip-7918.md
  lines 37-87]`. Status Final. After it, usage fell to 30% of target under BPO2 "yet the fee never
  touched the floor, and the reserve governed the update in 87% of BPO2 blocks" `[READ
  dl/arxiv-2610.16588.txt]`. So the blob "market" is now mostly a posted price indexed to another market.
- Capacity is now changed by parameter-only forks (EIP-7892, Final) `[READ status line]`.

**Inherent or implementation?** `[INFERRED]` Inherent to any controller whose target sits above
demand: with usage below target the price has no floor but the hard-coded one, and a hard-coded
floor in the native token is wrong after any price or capacity change. The lesson for a new chain is
to give every fee dimension a reserve price expressed in terms of some cost that actually binds.

**Post-quantum status.** The blob mechanism rests on KZG commitments over BLS12-381 (pairings).
The fee controller itself does not. L16 §0.2 records the December 2026 statements on pairings.

### 1.3 Multidimensional fees: theory and proposals

**Theory.**
- Diamandis, Evans, Chitra, Angeris: a single gas unit "hardcod[es] their relative prices", which
  "inhibits granular price discovery, limiting scalability and opening up the possibility of
  denial-of-service attacks"; prices per resource follow from a dual decomposition of the designer's
  loss `[READ abstract, ~/paperbin/2022-diamandis-evans-chitra-angeris-multidimensional-fee-markets-2208.07919.txt]`.
- Angeris, Diamandis, Moallemi: the average welfare gap to the best fixed prices is at most
  O(1/sqrt(T)), against worst-case adversaries, with a matching lower bound `[READ abstract]`.
- Ben Eliezer and Nisan (v2, June 2026): with several dimensions "EIP-1559 by itself does not
  guarantee any good approximation"; a good approximation to offline-optimal welfare follows only
  "if the block builders manage to approximately optimize each block's welfare myopically" `[READ
  abstract, ~/paperbin/2025-online-block-packing-multidimensional-eip1559-2507.12357.txt]`.
  Read with the first result: prices converge on average, but packing a block under several
  constraints is a knapsack problem that someone must solve each block, which favours
  sophisticated builders. `[INFERRED]`
- Not read: Bahrani and Durvasula on heterogeneous fees
  (`~/paperbin/2024-bahrani-durvasula-ritual-resonance-heterogeneous-fees-2411.11789.pdf`).

**Proposals and their status on 2026-12-21.** `[READ status lines and abstracts in dl/eips/]`
- EIP-7706 "Separate gas type for calldata": **Stagnant**. A fee vector for execution, blob and
  calldata gas.
- EIP-7999 "Unified multidimensional fee market": **Draft**. One `max_fee` per transaction,
  fungible across resources; one update rule; "generalized reserve pricing"; calldata as the first
  added resource. It appears in neither the Glamsterdam meta EIP (7773) nor the Hegotá meta EIP
  (8081) `[READ both meta EIPs; grep for 7999 and 7706 returned nothing]`.
- **Scheduled for Glamsterdam** (EIP-7773, Last Call, deadline 2026-12-31; Hoodi activation
  time 2026-12-15; mainnet row empty in the EIP; L16 §2 has 26 January 2027 from the core-developer
  notes): EIP-2780 (intrinsic gas split by resource), EIP-7778 (block gas accounting without
  refunds), EIP-7976 (calldata floor from 10/40 to 64/64 gas per byte), EIP-7981 (access-list cost),
  EIP-8037 (state creation priced per byte with "an independent metering for state creation costs"),
  EIP-8038 (state access), with EIP-7732 and EIP-7928 as the structural changes `[READ
  dl/eips/eip-7773.md and the abstracts of 2780, 7778, 7976, 8037]`. In practice Ethereum is adding
  dimensions one resource at a time through floors and separate meters, not through a fee vector.
  `[INFERRED]`
- **Hegotá** (EIP-8081, Draft): scheduled are EIP-8141 Frame Transaction and EIP-8483 Post-Quantum
  Material Registration; considered are EIP-8131 "Unified Transaction Content Floor" and EIP-8279
  "Block Access List Byte Floor"; declined are EIP-7805 (FOCIL) and EIP-8115 "Batch priority fees at
  end of block" `[READ dl/eips/eip-8081.md]`.

**Elsewhere.** Solana's draft SIMD-0553 would replace the burned half of the per-signature fee by a
"resource fee", 100% burned, computed from requested cost units (compute, write locks, loaded
data) `[READ dl/simd/0553-resource-fee-burn.md Summary]`. Hedera prices signatures, bytes, keys
and gas as separate "extras" on a fixed schedule `[READ dl/hedera-fee.txt]`. Sui separates
computation from storage (§1.5).

### 1.4 Avalanche

ACP-176 proposes that the C-Chain "adopt a dynamic fee mechanism similar to the one introduced on
the P-Chain as part of ACP-103, with modifications to allow for block proposers (i.e. validators) to
dynamically adjust the target gas consumption per unit time"; before it the C-Chain had "a static
gas target of 15,000,000 gas per 10 second rolling window" `[SEARCH build.avax.network/docs/acps/176...]`.
Avalanche's explorer reports utilisation against "the ACP-176 target per second read from the block
headers", so it is live `[SEARCH academy.avax.network explorer page]`. All fees are burned `[RECALL]`.
The new idea relative to EIP-1559 is that capacity itself is voted by proposers, so the same
people set supply and collect nothing from price. I did not read the ACP text.

### 1.5 Sui: a reference price by validator survey, and a storage fund

**How it works.** `[READ dl/sui-gas.txt, from docs.sui.io/develop/transaction-payment/gas-in-sui]`
"All validators are surveyed at the start of each" epoch for the "price at which they are willing
to process transactions. The protocol orders these quotes and chooses the 2/3 percentile by stake
as the reference price." One reference price holds for the epoch; a gas price above it is "a tip
paid to the network in order to get higher priority"; "the vast majority of transactions" pay the
reference price. Storage is charged separately and up front into a storage fund; deleting data
returns a rebate ("The rebateable amount currently equals 99.99% of the storage fees" in the text I
fetched; I remembered 99%, so check before relying on the figure).

**What it buys.** A posted price users can plan around for a day, and storage paid for by the
party that creates it instead of by future validators.

**Cost and trust.** The price is set by the operators who are paid from it. The percentile rule
needs a weighting of validators; Sui uses stake. Any agreed weighting would do. `[INFERRED]`

**Pain.** A posted price cannot ration a spike, so Sui added per-object congestion control on top
(§2.2). Sui halted three times on 28-29 May 2026; two halts came from concurrent withdrawals from
one address balance admitted before execution, a fee-solvency failure and not a pricing failure
(prior-art `D2-lit-consensus-free-async-exec.md` §6).

### 1.6 Aptos, NEAR, Monad

- **Aptos.** A governance-set floor: "`txn.min_price_per_gas_unit`, currently 100 octas for
  ordinary transactions" `[SEARCH aptos.dev/build/guides/payments]`. Fees are burned `[RECALL]`.
  Storage is charged separately with refunds `[RECALL]`. A fixed floor with spare capacity is in
  effect a posted price.
- **NEAR.** The gas price adjusts per block `[RECALL]`. "On protocol version 86 and earlier,
  contracts also receive 30% of the gas they burn while executing. From protocol version 87
  (nearcore 2.14.0), all of it is burned" `[SEARCH docs.near.org/protocol/transactions/gas]`. So the
  one production experiment in paying a share of fees to the called application has ended; I did
  not find the reason and did not look for the proposal text.
- **Monad.** `[READ dl/monad-gas.txt]` "the gas charged for a transaction is the gas limit set in
  the transaction, rather than the gas used", "a design decision to support asynchronous execution":
  leaders build and validators vote before executing, and otherwise "a user could submit a
  transaction with a large gas_limit that actually consumes very little gas". Minimum base fee 100
  MON-gwei; block gas target 80% (120M gas) `[SEARCH docs.monad.xyz/developer-essentials/summary]`.
  This is the fee rule that order-then-execute forces, and pqois has the same structure.

### 1.7 Dollar-denominated EIP-1559 with a floor and a cap (Tempo, Arc)

- **Tempo** (mainnet since 18 March 2026 `[SEARCH tempo.com/faq]`). Gas prices are in attodollars
  (10^-18 USD). "Each block applies the EIP-1559 formula to the parent's base fee and gas used, then
  clamps the result to the floor and cap": floor 6 x 10^8, cap 1.2 x 10^10 attodollars per gas, gas
  target 10,000,000 per block. A transfer costs between $0.00003 and $0.0006. A priority fee above
  the base fee "moves a transaction ahead of others". "The gas used counts both payment and general
  lanes" `[READ dl/tempo-basefee.txt and dl/tempo-fees.txt]`. I could not fetch the page that
  defines the two lanes.
- **Arc** (public mainnet 16 September 2026 `[SEARCH arc.io pressroom]`). USDC is the gas token; the
  base fee follows an EWMA of utilisation, clamped to a minimum and maximum; "Unlike standard
  EIP-1559, Arc doesn't burn the base fee. Both the base fee and the priority fee are credited to
  the block's beneficiary" `[READ dl/arc-fee.txt lines 72-149]`.
- A cap means that above it the base fee no longer rations, and the priority fee (a first-price
  auction) does. Neither chain has had a published congestion event that I found. `[INFERRED]`

### 1.8 Bitcoin: pure pay-as-bid, and the security budget

Users bid a fee rate; the miner takes all of it; there is no base fee and no burn `[RECALL]`.
The Cambridge Centre for Alternative Finance (October 2026): "Fees averaged 0.67% of miner revenue
in the 90 days to 4 October 2026 and have rarely exceeded 5% since 2010. Substantial fee revenue
arises almost exclusively during congestion"; "daily fee changes are 11.7 times as volatile as price
changes over that window" `[SEARCH jbs.cam.ac.uk, "Funding Bitcoin's Future"; report not opened]`.
The open question is what pays for proof of work as the subsidy halves. It is the same question
pqois faces in a different form: a chain with no issuance must pay operators from fees or from
outside the chain (§4.2). Pay-as-bid is not truthful for users; that is what motivated EIP-1559
`[READ abstract, arXiv 2106.01340]`.

---

## 2. Local and per-resource fee markets

L16 §8 covers Solana's Gulf Stream, Jito, BAM, Alpenglow and the multiple-proposer line from the
sealing angle. This section is about pricing.

### 2.1 Solana

**How it works.** `[READ dl/simd/*.md unless tagged]`
- Base fee: "static 5000-lamport per-signature fee (2500 burned, 2500 to the leader)" `[READ
  0553 Summary]`. It prices signatures only: "Users pay a single static per-signature charge
  regardless of scheduler cost (compute, write locks, loaded data, etc.)" `[READ 0553 Motivation]`.
- Priority fee: a price per requested compute unit `[RECALL]`. Since SIMD-0096 (status Activated)
  100% goes to the leader; before, half was burned. The SIMD's stated motive is "To better align
  validator incentives" `[READ 0096]`; the argument made for it at the time was that a 50% burn made
  off-protocol payment (Jito tips, which are not burned) cheaper than the in-protocol fee `[RECALL]`.
- Contention limits: a per-account write-lock cap, raised from "a static 12M to 40% of the block CU
  limit" by SIMD-0306 (Activated), because "We are consistently hitting the current 12M CU cap".
  Block limits: SIMD-0256 to 60M (Activated); SIMD-0286 to 100M (marked Activated) and SIMD-0698,
  also titled "raise block limits to 100M" (Draft, created 2026-10-19). I did not resolve why both
  exist.
- There is no per-account protocol price. The "local fee market" is an emergent property: the
  leader's scheduler orders by priority fee per compute unit, and a transaction waits only behind
  others that lock the same accounts `[RECALL]`. SIMD-0110, which proposed an explicit per-account
  write-lock fee, is not among the 152 merged proposals `[READ dl/simd-list.txt]`.
- SIMD-0123 block revenue sharing with delegators: Review. SIMD-0290 relaxed fee-payer constraint:
  Accepted. SIMD-0326 Alpenglow: the file still says Review; L16 §8 has it live on mainnet since
  October 2026. SIMD-0550 (double the disinflation rate): Review; it says SIMD-0228 failed to reach
  quorum. SIMD-0553 resource fee burn: Draft `[READ status lines]`.

**Did it work under measured congestion?**
- *April 2024.* Average non-vote fees rose above 0.0002 SOL and the median also rose, to 0.00001862
  SOL `[SEARCH helius.dev/blog/solana-local-fee-markets, citing Blockworks Research]`. Most of the
  harm was not priced at all: transactions were dropped at the network layer before reaching a
  scheduler `[RECALL]`. A one-year study to July 2024 collected "over 1.5 billion failed
  transactions across more than 72 million blocks" and attributes them to "bot spamming for
  financial exploitation" `[READ abstract, arXiv 2504.18055]`.
- *November 2024.* Average fee above 0.0003 SOL, median 0.00000861 SOL, about 35 times lower
  `[SEARCH, same Helius page]`.
- *17-20 January 2025 (TRUMP and MELANIA launches).* "average fees rose to $0.37 while median fees
  stayed below $0.003" `[SEARCH coinmetrics.substack.com issue 336]`; "On January 19, the average
  fee paid was $0.41, but the median fee was $0.003" `[SEARCH messari.io state-of-solana-q4-2025]`.
  The same weekend shows the dependency: "Jito's block engine API became overwhelmed and experienced
  degraded performance for over three hours ... Median priority fees jumped 5000x, non-vote
  transaction count fell 66%, and compute units per block fell 50%" `[SEARCH
  helius.dev/blog/trump-solana-memecoin-records-trends-insights]`.
- *2026.* Real economic value was $51.0M in Q2 2026, of which priority fees $30.8M and Jito tips
  $9.9M; priority fees were 60% of the total in January 2026 `[SEARCH Blockworks posts on x.com]`.
  SIMD-0553 gives the burn side: "~648 SOL/day from signature fees alone" at about 3,000 TPS against
  "~60,000 SOL/day" of inflation `[READ 0553 Motivation]`.

**Reading.** `[INFERRED]` Fee isolation by declared write set works for the price of inclusion once
a transaction reaches the scheduler: three measured episodes show a mean two orders of magnitude
above the median. Three things it did not do. (1) It does not price ingress, so spam that costs
nothing when it fails still crowded out ordinary traffic in April 2024. (2) Part of the contended
demand was carried by an out-of-protocol auction (Jito); when that failed for three hours the
in-protocol median rose 5,000 times, so the isolation was partly a property of the two-venue
structure. (3) With no protocol price per account, the "market" is whatever the current leader's
scheduler does; a leader may ignore it.

**Inherent or implementation?** Ingress pricing and scheduler discretion are Solana-specific. The
need to declare write sets in the clear is inherent to any local market.

**Post-quantum status.** The mechanism has no cryptography. But it prices signatures at a flat
5,000 lamports each, which is the wrong shape for post-quantum signatures (§9), and the legacy
packet size could not carry one; SIMD-0742 (Draft, 2026-11-30) would raise the v1 transaction limit
"from 4096 to 8192 bytes" for a different reason (128 inline account addresses) `[READ 0742]`.

### 2.2 Sui: object-based local fee markets

`[READ dl/sui-lfm.txt, from docs.sui.io/guides/developer/objects/local-fee-markets]` After each
consensus commit the scheduler "Sorts all transactions in order of gas price, from highest to
lowest", estimates each one's execution cost, and keeps "a running tally of how much per-object
congestion budget is used". A transaction whose shared objects all have budget left is scheduled;
otherwise "it is deferred until the next commit", and after a bounded number of rounds it is
cancelled with `ExecutionCancelledDueToSharedObjectCongestion`. Read-only uses of a shared object
consume no budget. "Transaction priority is determined solely by gas price."

Admission is also priced by submission count: "Every transaction can be submitted to 3 validators
for consensus at no extra cost. A gas price of n times the reference gas price pays for n
submissions" `[READ, same]`. This is SIP-45 (prioritized transaction submission) `[SEARCH
github.com/sui-foundation/sips sip-45.md]`. It is a rare example of a fee that buys redundancy of
ingress and not position.

Unlike Solana this is a deterministic rule applied after ordering by every validator, so it cannot
be ignored by a proposer. It is the closest existing design to what an order-first, execute-later
chain with declared inputs would run. `[INFERRED]` It ranks by a clear gas price and needs the
shared-object list in the clear.

### 2.3 Monad and Sei

Monad has one global base fee and priority fee, charged on the gas limit (§1.6), and no per-object
price `[READ dl/monad-gas.txt]`. I did not research Sei's fee rules for this file; L16 §10 covers
Sei's Giga and Sedna from the sealing angle. This subsection is thin.

---

## 3. Fees that are not auctions, and admission without a visible bid

pqois is considering ticketed lanes for sealed transactions (prior-art `report.md` §6: "Tickets are
a pre-ordering admission step; Sui's history says to fold such steps into consensus blocks. A
sealed payload needs a clear fee envelope"). Every design below admits or rations without the
sender posting a bid that others can outbid.

### 3.1 Fixed and dollar-denominated fees

**Hedera.** `[READ dl/hedera-fee.txt, from docs.hedera.com/learn/core-concepts/fee-model]` "All
fees are defined in USD as tinycents and converted to HBAR at the current network exchange rate
before being charged." The current schedule (HIP-1261) is a base fee plus "extras" for signatures,
bytes, keys and gas, each with an included allowance (one signature and 1,024 processing bytes in
the node fee). The total is `nodeFee + networkFee + serviceFee`; the network fee is "a configurable
multiplier of the node fee (default: 9x)". There is no auction. Rationing is by per-transaction-type
throttles `[RECALL]`. HIP-1313 "introduces an optional high-volume lane for entity-creation
transactions above the standard throttle" with congestion pricing `[READ, same file, one sentence]`.
So Hedera already has the shape "fixed price in the ordinary lane, priced overflow lane".
- Cost: an exchange-rate oracle operated by the governing council `[RECALL]`.
- Pain: I did not find or check a spam post-mortem. Thin.
- Post-quantum: the schedule charges per signature and per byte beyond an allowance, which is the
  right shape for large signatures (§9).

**XRP Ledger.** "The transaction cost is a small amount of XRP destroyed to send a transaction,
which protects the ledger from spam"; these are "neutral fees" that "are not paid to anyone"
`[SEARCH xrpl.org/docs/concepts/transactions/transaction-cost and .../fees]`. The minimum scales
with server load and there is an open-ledger queue ordered by fee level `[RECALL]`, so under load it
becomes an auction with the proceeds burned.

**Stablecoin chains (Tempo, Arc, Plasma).** Mechanics are in §1.7. What is new in 2026:
- Tempo has no native token. Each validator names the stablecoin it wants; a "Fee AMM" converts the
  payer's stablecoin at a fixed 0.9970; "Before a transaction runs, Tempo checks that the pool can
  cover the highest possible fee and reserves that amount" `[READ dl/tempo-fees.txt; SEARCH
  tempo.com/docs/concepts/fees/fee-amm for the pool rule]`. **Incident:** "On Nov 9, 2026, the
  mainnet pathUSD to OUSD pool ran dry, and pathUSD fees failed in OUSD validators' blocks"
  `[SEARCH, same page]`. A fee paid in an asset the block's producer does not want adds a liquidity
  dependency to admission. That is specific to letting each validator choose its token. `[INFERRED]`
- Tempo's pre-charge rule is the one the prior-art report asks for: "Before execution, the
  FeeManager takes the highest possible fee, gas limit times gas price, from the fee payer ...
  After execution, Tempo refunds the unused part ... Tempo never includes a transaction that fails
  this check, so it costs nothing. A transaction that a block includes and that then reverts still
  pays its fee" `[READ dl/tempo-fees.txt]`.
- Plasma (mainnet beta 25 September 2025) sponsors plain USDT transfers from a foundation-funded
  paymaster, with "lightweight identity verification (options include zkEmail attestations and
  Cloudflare Turnstile) and rate limits of approximately 5 free transfers per 24 hours per wallet"
  `[SEARCH coincub.com and blockeden.xyz; no primary source opened]`. This is admission by identity
  check plus quota, paid by a sponsor.

### 3.2 Resource staking (Tron, EOS)

**How it works.** Holding or staking the native token entitles an account to a share of the chain's
capacity per unit time; a transaction consumes that allowance and pays nothing, or burns tokens if
the allowance is short `[RECALL]`.

**Tron in 2026.** `[SEARCH github.com/tronprotocol/tips/issues/941, "TRON Quarterly Transaction Fees
Review - Q3 2026", a community analysis, not a team post-mortem]` The energy unit price was cut from
210 to 100 sun on 2025-08-29 (committee proposal 104). "staking now covers more than 90% of on-chain
energy": 90.2% in Q3 2026. In September daily burn covered 60% of issuance and net supply growth was
+0.60% annualised, "the eleventh positive month in a row". The pattern: when the pay-per-use price
falls, usage migrates further to the staked allowance and burn revenue falls with it.

**EOS** (renamed Vaulta in 2025 `[RECALL]`). Staked CPU and NET; in late 2019 an airdrop token
(EIDOS) that rewarded transactions congested CPU for ordinary users, and the chain moved to a rental
("PowerUp") model in 2021 `[RECALL; no source opened]`.

**What it buys.** Fees that look like zero to the user and a spam bound proportional to capital.
**Pain.** Capacity becomes an asset that large holders rent out; small users are priced by the
rental market instead of by the protocol. **For pqois:** it stakes the chain's own token for
capacity, which is a form of token staking; staking an external asset (a stablecoin deposit that
earns tickets per epoch) keeps the mechanism and avoids the conflict. `[INFERRED]`

### 3.3 Reverse gas: the application pays (Internet Computer)

"Canisters pay for the resources they consume and operations they perform using cycles. The price of
cycles is pegged to XDR ... 1 trillion cycles = 1 XDR"; cycles are minted by converting ICP at the
current rate `[SEARCH docs.internetcomputer.org/references/cycle-costs and /concepts/cycles]`. The
user sends a request with no fee. Spam defence moves into the application: a canister can reject an
ingress message before paying for it, and must rate-limit its own callers `[RECALL]`. A drained
canister stops; that is the known failure mode `[RECALL; no incident source opened]`.

### 3.4 Sponsored transactions and paymasters

The payer and the sender are different parties. Deployed forms: Tempo ("The fee payer is the sender,
or a sponsor that co-signs the transaction") `[READ dl/tempo-fees.txt]`; Solana's fee payer field,
with SIMD-0290 "relax fee payer constraint" Accepted `[READ status line]`; Sui sponsored
transactions and ERC-4337 paymasters `[RECALL]`; EIP-7702 (Final) and EIP-8141 "Frame Transaction"
(Draft, scheduled for Hegotá) on Ethereum `[READ status lines; I did not read the 171 kB EIP-8141
text]`. For a sealed transaction, sponsorship is the natural fee envelope: the sponsor's signature
and balance are in the clear, the sender's are inside the seal. The sponsor then learns that it
paid for something it cannot read, so it needs its own admission rule (quota per user, as Plasma
does). `[INFERRED]`

### 3.5 Feeless designs with rate limits

- **IOTA.** IOTA 2.0 promised feeless transactions rationed by Mana, an allowance that accrues to
  token holders `[SEARCH mdpi.com/1424-8220/25/11/3408]`. It was not shipped. The IOTA Rebased
  proposal replaced it: "One significant change would be introducing a fee-based transaction and
  congestion control model. This has been heavily debated, especially regarding replacing IOTA
  2.0's opportunity-cost-based Mana model. The IOTA Foundation believes that the market and our
  partners clearly prefer a direct-fee model, especially when it comes to smart contracts. This
  also massively simplifies the protocol" `[SEARCH govern.iota.org/t/iota-rebased-governance-proposal/1768]`.
  The best-known feeless design was abandoned by its own team before launch.
- **Nano.** Each block carries a small proof of work; there are no fees `[RECALL]`. A sustained spam
  attack in March 2021 saturated nodes; the response was a bounded backlog and prioritisation by
  account-balance bucket and least-recently-used order `[SEARCH reddit.com/r/nanocurrency posts
  "Bounded block backlog post by Colin" and "Spam and v22 explained"; pointers only, the team's
  write-up not opened]`. Proof of work as a rate limit favours attackers with hardware over phones.
- **Rate-limiting nullifiers (RLN).** A member of a registered set proves in zero knowledge that it
  is a member and has not exceeded one message per epoch; exceeding it reveals the member's secret
  so its stake can be slashed `[RECALL]`. "As of August 2024, RLN is deployed only on Sepolia
  testnet" for Waku, with a recommended 600-second epoch for a first mainnet deployment `[SEARCH
  lip.logos.co/messaging/core/raw/rln-contract.html]`. I did not find its December 2026 state. RLN
  as built uses a pairing-based SNARK over BN254 `[RECALL]`, which L16 §0.2 reports the Ethereum
  Foundation now treats as insecure against classical attackers. A hash-based SNARK would replace
  it at a proof size of tens to hundreds of kilobytes `[INFERRED]`.
- **Anonymous tokens (Privacy Pass).** RFC 9576 architecture is in paperbin
  (`~/paperbin/2024-rfc9576-privacy-pass-architecture.pdf`, not reread). An issuer signs
  blinded tokens after some check; the redeemer cannot link redemption to issuance. Deployed token
  types use blind RSA or an elliptic-curve VOPRF `[RECALL]`, so they are not post-quantum. The
  post-quantum version measured by Cloudflare: tokens of "85-175 KB", generation "0.3-5 s",
  verification "20-30 ms", at "a proof security level of 115 bits", built from a STARK over a
  Dilithium variant `[READ dl/eprint-2023-414.txt abstract; ePrint 2023/414]`. A lattice
  rate-limited-token paper exists `[SEARCH title only: "Lattice-Based Rate-Limited Tokens in the
  Random Oracle Model"]`; not read.

**What this says about ticketed lanes.** `[INFERRED]`
1. Every working no-bid admission scheme has a *quota keyed to something scarce*: stake (Tron),
   balance (Nano's buckets), identity (Plasma), membership (RLN), an issuer's check (Privacy Pass),
   a prepaid application balance (ICP), or a per-type throttle with a fixed price (Hedera).
2. The feeless ones that had no scarce key (Nano before 2021, IOTA's first network) were spammed or
   never shipped.
3. A ticket that hides who is spending it costs about 100 kB post-quantum today, against a few
   kilobytes for a ticket that is just a signed, numbered voucher. If payer anonymity is not
   required at the ticket layer (the anonymity layer is in
   `~/dev/dregg-winter-workshop/docs/papers/consensus-release/lanes/L24-anon-pir/report.md`, L24 below), the cheap version is a prepaid
   voucher bought in the clear in an earlier block and spent by revealing a hash preimage.
4. Tempo and Hedera both run two lanes with different rules. Neither is sealed, but they are
   precedent for capacity reserved by transaction class.

---

## 4. Who receives fees, and why it matters

### 4.1 The options and what each does

| Recipient | Systems | What it does to incentives |
|---|---|---|
| Burn | Ethereum base fee; XRPL; NEAR since protocol version 87; Aptos `[RECALL]`; Avalanche `[RECALL]`; half of Solana's base fee | Removes the producer's reason to stuff blocks or collude with users on the burned part (Chung-Shi Thm 1.4). Needs an asset whose holders benefit from burning. Users and producers can still move payment off chain to avoid it |
| The block's producer | Bitcoin; Ethereum priority fee; Solana priority fee (SIMD-0096); Tempo; Arc | Simple; pays for inclusion. Makes each slot worth what can be extracted in it, which drives timing games, builder markets and the bribery budget for censorship |
| All validators, per epoch | Sui (gas fees pooled and split by stake `[RECALL]`); Cosmos-style fee distribution `[RECALL]` | Weakens the per-slot incentive; a producer still controls ordering, so extraction moves to side payments |
| Delegators, by rule | Solana SIMD-0123 (Review) `[READ]` | Passes producer revenue to whoever allocates leader slots |
| Treasury or DAO | Arbitrum Timeboost: 1,090.706 ETH to the DAO by 15 Sep 2025 `[SEARCH arXiv 2509.22143]` | Turns ordering rent into a budget line; then the treasury has a stake in the rent continuing |
| The called application | NEAR until protocol version 86 (30% of gas) `[SEARCH]`; "MEV taxes" (§7.5) | Returns value to where it originates; needs the application to be identifiable outside any seal |
| A storage fund | Sui `[READ dl/sui-gas.txt]` | Pays future operators for data stored now |

**Evidence that the recipient changes behaviour.**
- *Off-chain agreements.* Solana burned half of priority fees and none of Jito tips until SIMD-0096;
  the SIMD changed it to 100% to the validator "To better align validator incentives" `[READ]`.
  Ethereum builders pay proposers through the bid, and the gas priority fee in MEV-Boost blocks goes
  to the builder `[SEARCH zklabsresearch.com, errata 3]`.
- *Timing games.* When the producer keeps what arrives during its slot, waiting pays. Schwarz-Schilling
  et al. model this and find (May 2023) that "timing games are worth playing" though "not currently
  being exploited" `[READ abstract, arXiv 2305.09032]`. They were later played by large operators
  `[RECALL; I found no 2026 measurement and this is thin]`.
- *Censorship.* If the fee a censored transaction would pay goes to the producer, censoring costs
  the producer that fee; Fox, Pai and Resnick define censorship resistance as "the amount it would
  cost the adversary to censor a transaction for a fixed interval of time as a function of the
  associated tip" and show a single-proposer chain has too little of it for a one-block auction
  `[READ abstract, arXiv 2301.13321]`. A burned fee gives the producer no reason to include at all
  beyond the tip. `[INFERRED]`

### 4.2 How chains without issuance-to-stakers pay operators

pqois has no staking token and its validator payment model is open. What exists:

| Chain | How operators are paid | Source |
|---|---|---|
| XRP Ledger | Not at all. "the XRP Ledger offers no direct reward for validating. That attracts natural stakeholders, businesses and institutions that benefit from the ledger's reliability" | `[SEARCH xrpl.org/blog/2026/xrpl-validators-who-runs-the-xrp-ledger]` |
| Stellar | Not at all; fees go to a pool no validator receives | `[RECALL]` |
| Tempo | Fees in a stablecoin of the validator's choice, to the block's validator. Validators "include MoneyGram, Stripe, Visa, and Zodia Custody"; "on a path towards permissionless validation" | `[READ dl/tempo-fees.txt; SEARCH tempo.com/faq]` |
| Arc | Base fee and priority fee in USDC "credited to the block's beneficiary"; proof-of-authority validators | `[READ dl/arc-fee.txt; SEARCH dwellir.com]` |
| Hedera | Fees split into node, network and service parts; council members run nodes; HIP-1064 adds "Daily Rewards For Active Nodes" denominated in USD | `[READ dl/hedera-fee.txt; SEARCH hips.hedera.com/HIP/hip-1064.html, page not parsed]` |
| Internet Computer | Node providers are paid by governance at rates fixed in XDR; cycles paid by applications are burned | `[RECALL]` |
| Bitcoin, in the limit | Fees only; 0.67% of miner revenue in the 90 days to 4 Oct 2026 | `[SEARCH CCAF]` |
| Solana (the reverse flow) | Validators *pay*: a "validator admission ticket" of 1.6 SOL per epoch replaces about 2 SOL per epoch of vote fees, "an economic barrier to having too many voting validators" | `[READ dl/simd/0357-alpenglow_validator_admission_ticket.md]` |

Four models, then: (a) pay nothing and rely on operators who need the chain; (b) pay the block's
producer in a stable asset from fees; (c) pay all operators a fixed salary in a stable unit from a
treasury that fees refill; (d) charge operators an admission fee. `[INFERRED]` Models (a) to (c) are
all in production on chains with a known, permissioned validator set of tens of members. None is in
production with an open set. Solana's ticket (d) is an admission price layered on staking; on a
chain without staking it would be a Sybil cost in its own right, which belongs to landscape piece 01
(`~/dev/pqois/docs/landscape/01-sybil-membership.md`).

A point specific to pqois: under (b), sealing removes most of what makes a slot valuable to its
producer, so pay-the-producer becomes close to a flat per-slot payment and the timing-game and
side-payment arguments above weaken. Under (c) the producer has no reason to include anything
beyond avoiding blame, so inclusion needs its own rule (§7.2). `[INFERRED]`

---

## 5. Transaction-fee-mechanism theory

A transaction fee mechanism has an inclusion rule (run by the producer), a confirmation rule, a
payment rule and a producer-revenue rule (the last three run by the protocol). The difference from
classical auctions is that the auctioneer is strategic and can make binding side contracts with
bidders `[READ dl/eprint-2022-1294.txt abstract]`.

### 5.1 The notions

- **UIC / DSIC**: truthful bidding is a dominant strategy for a user.
- **MIC / MMIC**: the producer's best strategy is to run the mechanism as written (MMIC:
  for a producer that is myopic, caring only about the current block).
- **c-SCP**: no coalition of the producer and up to c users gains by deviating. **OCA-proof**
  (Roughgarden): no off-chain agreement between the producer and *all* users beats the on-chain
  outcome. `[READ dl/eprint-2021-1474.txt abstract for UIC, MIC, SCP; READ abstract of arXiv
  2106.01340 for MMIC and OCA; the precise definitions are RECALL]`

### 5.2 The theorems, with assumptions

1. **Roughgarden (EC 2021).** EIP-1559 is MMIC and OCA-proof, and DSIC unless the base fee is too
   low for demand. The tipless mechanism is MMIC and DSIC, and OCA-proof unless the base fee is too
   low `[READ abstract]`. Assumptions: passive, myopic producer; quasi-linear users; one resource.
2. **Chung and Shi (SODA 2023), Theorem 1.1.** "Suppose that the block size is finite. There does
   not exist a non-trivial, single-parameter transaction fee mechanism (TFM) that simultaneously
   satisfies UIC and 1-SCP. Moreover, this impossibility holds for both deterministic and randomized
   mechanisms" `[READ dl/eprint-2021-1474.txt lines 214-217]`. Plain model: the producer sees all
   bids and chooses the block.
3. **Chung and Shi, Theorem 1.4.** "Any (randomized) TFM that satisfies both UIC and 1-SCP must
   always pay the miner nothing ... regardless of whether the block size is infinite or finite, and
   regardless of whether the TFM has a burn rule or not" `[READ, lines 365-369]`. Consequence in
   their words: for "a mechanism like EIP-1559 that has non-trivial user payment and satisfies all
   three properties in the infinite block size regime, a burn rule is necessary".
4. **Chung and Shi, Theorems 1.2 and 1.3.** Under a relaxed notion (an injected fake bid has an
   expected cost, "gamma-strict utility") a "burning second-price auction" is UIC, MIC and c-SCP for
   any finite block size; it is randomised and needs trusted on-chain randomness, and as gamma goes
   to 0 the number of confirmed transactions goes to 0. A deterministic mechanism that ever
   confirms two bids cannot be weakly UIC and 2-weak-SCP `[READ, lines 303-330]`.
5. **Shi, Chung, Wu (2022), approximate incentive compatibility, plain model.** Theorem 1.2: under
   epsilon-UIC, epsilon-MIC and epsilon-SCP with one colluding user, expected producer revenue is at
   most 6n(epsilon + sqrt(epsilon) E[sqrt(x)]) for n users. Theorem 1.3: with block size k, social
   welfare is at most about O(k^3 epsilon) (up to logarithmic factors), so approximate notions do
   not scale `[READ dl/eprint-2022-1294.txt lines 238-258]`.
6. **Bahrani, Garimidi, Roughgarden (2023), active block producers.** If the producer has its own
   private value for block contents (their model of MEV), Theorem 3.1: a mechanism that is DSIC for
   users and incentive compatible for such producers has a payment rule that is identically zero
   (the statement continues past what I read; the abstract's version is "no non-trivial or
   approximately welfare-maximizing transaction fee mechanism can be incentive-compatible for both
   users and block producers"). Theorem 3.4: the tipless mechanism is approximately DSIC with a loss
   that "scales precisely with the value extractable by the block producer from users'
   transactions". Their reading: this is "a mathematical justification for ... order flow auctions,
   block producer competition, trusted hardware, or cryptographic techniques" `[READ
   ~/paperbin/2023-bahrani-garimidi-roughgarden-active-block-producers-2307.01686.txt
   abstract and lines 149-150, 658, 843, 898]`.

### 5.3 What cryptography changes

**Enforcing the allocation rule (Shi, Chung, Wu, the "MPC-assisted model").** The producers jointly
run the mechanism in MPC, so a producer cannot see bids before the block is fixed and cannot choose
which bids enter. `[READ dl/eprint-2022-1294.txt lines 330-445]`
- It does *not* lift the zero-revenue bound: "the MPC-assisted model does not help us circumvent
  the zero miner revenue lower bound, even for Bayesian notions of equilibrium".
- Theorem 1.6 (positive). "posted price auction with random selection": fix a reserve r; every bid
  at least r is a candidate; "Randomly choose up to block size k candidates to confirm. Any
  confirmed bid pays r. All payment is burnt and the miner revenue is 0." It "satisfies UIC, MIC,
  and (rho, 1)-SCP in the ex post setting for an arbitrary rho" (rho is the fraction of colluding
  producers, with one colluding user). They note the gain comes from "the enforcement of the
  allocation rule", not from hiding bids.
- Theorem 1.7 (negative). For c >= 2 colluding users, "No (possibly randomized) MPC-assisted TFM
  with non-trivial utility can simultaneously achieve Bayesian UIC, Bayesian MIC, and Bayesian SCP
  for (rho, c)-sized coalitions, assuming finite block size." The attack is a user with value just
  at r dropping out so a friend with high value is surely confirmed.
- Theorem 1.8. A "diluted posted price auction" gets strict UIC, strict MIC and epsilon-SCP for any
  (rho, c) and scales to Theta(M k) welfare when values are bounded by M.

**Reading for pqois.** `[INFERRED]` An encrypted mempool with a deterministic post-ordering rule is
an enforcement of the allocation rule in their sense: validators cannot select by content. The
mechanism the theory then recommends is strikingly close to "ticketed lanes": a posted price,
random (or first-come) selection among those who pay it, payment not to the producer. The theory
also says what it cannot give: once two users can coordinate, some manipulation remains, and the
producer of the block cannot be paid from that block's bids without reopening collusion. Paying
operators from a pool across many blocks is outside the model of these theorems and is how deployed
chains escape (§4.1).

**Commitments and credibility (single-item auctions).** Akbarpour and Li's trilemma: an optimal
auction cannot be all of truthful, credible (the auctioneer cannot gain by undetectable cheating)
and bounded-round; the first-price auction is the unique credible one-round optimal auction, the
ascending auction the unique credible truthful one `[READ
~/paperbin/2020-ferreira-weinberg-credible-auctions-commitments-2004.01598.txt
introduction]`.
- Ferreira and Weinberg: with cryptographic commitments, a two-round auction is optimal,
  strategyproof and credible when values are MHR; extends to alpha-strongly-regular values up to
  epsilon; "this construction cannot be extended to regular distributions, nor can the epsilon be
  removed with multiple bidders" `[READ abstract]`. Bidders post collateral that is lost if they
  do not open `[RECALL]`.
- Chitra, Ferreira, Kulkarni: with a censorship-resistant broadcast channel the auctioneer "can only
  inject messages into the communication channel but not delete, delay, or modify the messages from
  legitimate buyers"; this gives "the first instance of an auction that is credible only if
  communication is decentralized" and a two-round credible, strategyproof, optimal auction for
  alpha-strongly-regular values `[READ abstract,
  ~/paperbin/2023-chitra-ferreira-kulkarni-credible-auctions-broadcast-2301.12532.txt]`.
  The assumption doing the work is censorship resistance of the channel, which is what inclusion
  lists and multiple proposers try to supply (§7).
- Ferreira (September 2026): putting the whole auction in MPC gives the auctioneer a "free option"
  by Cleve's impossibility of fair coin flipping: "they can learn the auction's outcome and
  unilaterally abort if the revenue is unsatisfactory", and "no finite penalty suffices for
  heavy-tailed distributions". The fix is to use MPC only to reveal the winner's identity and no
  payment information, then reveal sequentially with a penalty of at least the sum of the bidders'
  optimal revenues, which is tight `[READ abstract,
  ~/paperbin/2026-credible-auctions-mpc-gadgets-leakage-under-abort-2609.27402.txt]`.
  This is the same free option that ePBS records for a single revealer (L16 §2, §22 lesson 2). A
  threshold release with honest majority does not have it, because no single party can abort.
  `[INFERRED]`

**Post-quantum status of this section.** The theorems are information-economic; they need
commitments (hash-based is enough) and, for the MPC-assisted model, either generic MPC or a
threshold release. No pairing is needed by the theory.

---

## 6. MEV as measured

### 6.1 Kinds

- **Arbitrage** between on-chain venues, and between an on-chain venue and a centralised exchange
  (CEX-DEX). The second depends on an outside price and on time, not on reading other users'
  transactions.
- **Sandwiching**: buying before and selling after a visible user trade. Needs to read the victim.
- **Liquidation** and other first-come opportunities created by on-chain state.
- **Latency races** for any of the above where order is by arrival.
- **Spam**: many speculative transactions "whose profitability is resolved only at execution time"
  `[READ abstract, arXiv 2604.00234]`.
Daian et al. named the category and the priority gas auction in 2019 and argued that fees paid for
ordering are "a systemic risk to consensus-layer security" `[READ abstract, arXiv 1904.05234]`.

### 6.2 Ethereum

- **Builder concentration, today.** Relayscan, fetched 2026-12-21 (24-hour view by default): Titan
  53.71% of relay-delivered blocks, BuilderNet 16.91%, Quasar 15.76%, Eureka 5.95%, bombora 2.75%,
  Zeus 2.26%; beaverbuild, one of "the two market leaders" in the free-option paper's sample
  `[SEARCH arXiv 2509.24849 body]`, 0.03%. Relay share of payload deliveries: Ultra Sound
  31.22%, Titan relay 30.48%, Aestus 20.21%, bloXroute regulated 11.55%, Flashbots 4.94%, Agnostic
  1.44% `[READ dl/relayscan.html, relayscan.io]`. Titan runs both the largest builder and the
  second-largest relay.
- **Over time.** Six months and 1.05 million relay-delivered blocks: Titan 47.15%, Flashbots/BuilderNet
  31.05%, Quasar 14.52%; "Titan and Flashbots/BuilderNet remain first and second in every regime"
  of direct payment size `[READ abstract; SEARCH Table 1; arXiv 2612.28243, 17 Dec 2026]`. Titan
  stayed between 48.8% and 54.1% in every month from October 2025 to October 2026; BuilderNet fell
  from 29.8% to 15.0% `[SEARCH blog.stake.fish/mev-boost-relays-2026]`. About 90% of blocks come
  through MEV-Boost `[SEARCH, King's College London paper "Strategic Bidding Incentives in Ethereum
  Block Building Auctions"]`.
- **Relay overlap.** In one week of October 2026, Ultra Sound delivered 92.2% and Titan 89.1% of
  MEV-Boost blocks, because builders send the same block to several relays `[SEARCH stakefish]`.
  Relays are redundant; builders are not.
- **Size.** Gas priority fees about 53,049 ETH in the year to 2026-10-01, about 5% of issuance over
  the same period `[SEARCH zklabsresearch.com; arithmetic mine]`. I did not obtain a primary total
  for MEV-Boost payments or for extracted MEV by kind in 2026; this is thin.
- **Sandwiches on "protected" flow.** A three-year study finds 30,607 sandwich attacks on Ethereum
  against transactions sent through private RPCs or order-flow auctions, plus 2,875 victims exposed
  by reorged blocks; exposure came from "order-flow auctions and reorged blocks" `[READ abstract,
  arXiv 2609.28115]`.
- **The free option in ePBS.** For an 8-second window, withholding the payload would have been
  profitable in 0.82% of historical blocks on average and "up to 6% of blocks on high-volatility
  days"; builders dependent on CEX-DEX arbitrage are likelier to exercise it `[READ abstract, arXiv
  2509.24849 v3, Jan 2026]`.
- **The relay incident.** 3 April 2023, about $20M taken from a revealed block (L16 §7).

### 6.3 Solana

- **Sandwiching, late 2026.** Over a three-month snapshot of 23.6 billion transactions, detected
  sandwich attacks "generated USD 2.8M in profits"; 95.2% of attacks were on Pump.fun pools; the top
  20 attackers took about 64% of profit; Jito bundle sandwiches were only 0.17% of all (480, $6.0K),
  consistent with Jito's `dontfront` rule; 58,932 transactions carrying that flag were still
  sandwiched outside bundles ($335K); the authors identify "two mechanisms through which attackers
  leverage validator privileges" `[READ abstract; SEARCH body text; arXiv 2612.13805, Dec 2026]`.
- **Protected flow.** 28.0 million sandwich attacks on Solana against transactions "intended to be
  protected from front-running" over three years, with "validator- and application-level exposure"
  `[READ abstract, arXiv 2609.28115]`.
- **Private mempool history.** Solana has no public mempool; Jito ran one for searchers and closed
  it in March 2024 `[RECALL]`. Private replacements appeared: one validator and RPC operator,
  DeezNode, was reported to have earned over $13 million in a month from sandwiching `[SEARCH,
  Binance repost of a news article; no primary source]`. Marinade, Jito and the Solana Foundation
  removed delegations from more than 50 validators `[SEARCH, news headline; no primary source]`.
  The response was social (delegation blacklists), because the protocol gives a leader full control
  of order.
- **Revenue.** §2.1: Q2 2026 real economic value $51.0M, priority fees $30.8M, Jito tips $9.9M
  `[SEARCH]`.
- **Failed transactions.** 1.5 billion in the year to July 2024 `[READ abstract, arXiv 2504.18055]`.
  "On Solana MEV bots consume 40% of blockspace but only pay 7% of fees" `[SEARCH, x.com post by the
  author of the Flashbots article]`.

### 6.4 Low-fee chains, fast blocks, first-come-first-served

- **Spam as the binding limit.** "Spam bots across multiple rollups are consuming more than 50% of
  gas and paying less than 10% of fees. Between November 2024 to February 2025 Base added 11M in
  gas/s throughput and almost all of it was consumed by spam bots" `[SEARCH
  writings.flashbots.net/mev-and-the-limits-of-scaling, June 2025]`. A later paper models it and
  reports that on Base and Arbitrum "spam grew sharply as block capacity was scaled up and fell when
  minimum gas prices were introduced"; "spam takes an increasing share of each additional unit of
  block capacity" `[READ abstract, arXiv 2604.00234 v3, Oct 2026]`. The remedy that worked was a
  *minimum fee*, not an auction.
- **First-come-first-served.** On Tron, "first-come-first-served ordering ... fails to prevent
  latency-based front-running" (38,567 protected-flow sandwiches) `[READ abstract, arXiv
  2609.28115]`. Arbitrum's own reason for replacing FCFS with Timeboost was the latency race
  `[RECALL]`.
- **Selling the head of the queue.** Timeboost, January 2025 to April 2026, 48.5 million express-lane
  transactions and 494 thousand auctions: "three entities winning 99.74% of auctions"; use is
  "mainly ... CEX-DEX arbitrage"; "approximately 30% of timeboosted transactions revert"; resale
  markets "struggle to sustain themselves"; DAO revenue fell as resale moved to pay-per-transaction
  `[READ abstract, arXiv 2509.22143 v3, Oct 2026]`. Total DAO revenue to 15 September 2025:
  1,090.706 ETH, about $4.9M `[SEARCH, same paper]`.
- **Short blocks with whitelisted builders.** On BNB Smart Chain, April 2025 to February 2026, two
  builders "produced over 87% of blocks and captured about 90%+ of MEV profits"; the short interval
  and whitelist "collapse the contestable window for MEV competition, amplifying latency advantages"
  `[READ abstract, arXiv 2602.15395]`.

### 6.5 What the measurements say

`[INFERRED]`
1. Content-reading MEV (sandwiches) is the smaller and falling part where any protection exists:
   $2.8M in three months on Solana in late 2026, mostly on one launchpad. Sealing addresses it.
2. The larger, persistent part is CEX-DEX arbitrage and probing spam, which read public state and
   outside prices, not other users' transactions. **Sealing does not touch these.** They respond to
   block time, minimum fees, batch clearing and who holds the first position.
3. Wherever ordering is sold, two or three firms buy nearly all of it (Titan and one other on
   Ethereum; three bidders on Arbitrum; two builders on BSC). This is consistent across four
   different mechanisms, so it is a property of the activity (scale economies in latency, inventory
   and order flow), not of any one auction design.
4. Every "protected" channel that works by showing transactions to a trusted party leaked in
   measurable volume.

---

## 7. Ordering-market designs other than sealing

L16 covers the sealing side of ePBS and FOCIL (§2), SUAVE, BuilderNet and the relay precedent (§7),
Jito and BAM (§8), Timeboost (§12), Unichain (§13), Espresso (§14) and Chainlink FSS (§15). The
prior-art note `~/dev/pqois/docs/prior-art/E-lit-mcp-simplex-sigfree.md` covers the
multiple-proposer protocols. What follows is the economics.

### 7.1 Proposer-builder separation, and its enshrined form

**Idea.** The proposer sells the right to fill its block to the highest bidder, so that proposers
need no sophistication and earn the competitive value of the block `[RECALL]`. **Deployed:**
MEV-Boost, about 90% of Ethereum blocks (§6.2), with trusted relays. **Enshrined:** EIP-7732, Last
Call (deadline 2026-11-01 `[READ dl/eips/eip-7732.md header]`), scheduled for Glamsterdam `[READ
dl/eips/eip-7773.md]`. The protocol replaces the relay: the builder's bid is in the beacon block,
payment is debited from the builder's in-protocol balance, and a payload-timeliness committee votes
on whether the payload arrived `[SEARCH ethresear.ch/t/epbs-distilled/25800]`.
**What it buys.** Proposer simplicity; removal of the relay as a trusted party. **Cost.** A second
committee and a split slot. **Pain.** Builder concentration (§6.2); the 2023 relay loss; the free
option (§6.2). **Strongest version.** ePBS with a short option window or a penalty for withholding
`[READ abstract, arXiv 2509.24849]`. **Under sealing.** A builder that cannot read transactions has
nothing to optimise, so the builder market disappears along with its concentration. `[INFERRED]`
**Post-quantum.** Bids and payloads are signed with BLS today; EIP-8483 (Draft, scheduled for
Hegotá) lets a validator or an EIP-7732 builder register a leanXMSS public key `[READ
dl/eips/eip-8483.md abstract]`.

### 7.2 Inclusion lists

FOCIL (EIP-7805, Draft): a per-slot committee publishes lists of transactions that the block must
include, enforced by attesters through fork choice (L16 §2). It is listed as Declined for Hegotá in
EIP-8081 `[READ dl/eips/eip-8081.md]`; L16 §0.2 records that it was dropped in favour of
post-quantum work. Economics: it caps what a builder can extract *by exclusion* and does nothing
about order. Under sealing the list members cannot see what they are forcing in, which is fine: the
rule is "include every envelope that pays the fee and that I saw by the deadline". A proposed
companion, EIP-8369 "VOPS Profiles for FOCIL Eligibility", is only Proposed `[READ, same]`.

### 7.3 MEV burn, execution tickets, attester-proposer separation

Research proposals, none scheduled in Glamsterdam or Hegotá `[READ both meta EIPs]`.
- **MEV burn**: attesters observe builder bids and require the block to burn at least a floor
  derived from them, so the proposer does not keep the block's value `[RECALL; SEARCH title
  "The price is right: Realigning proposer-builder incentives with predictive MEV-burn",
  ethresear.ch 18656]`.
- **Execution tickets**: the protocol sells, in advance, tickets that confer the right to propose an
  execution block in a later random slot; "you simply burn the full price of the ticket" `[SEARCH
  notes.ethereum.org/@mikeneuder/et, draft]`.
- **Attester-proposer separation**: validators only attest; the proposing right is sold by auction
  or ticket to a separate set `[RECALL]`.
All three aim at one thing: stop the per-slot value from reaching the validator, so that timing
games and the pull towards sophisticated validators end. They are the Ethereum-specific form of the
§4 question. For pqois they suggest one concrete option: if any ordering right is ever sold (an
express lane, a first position), sell it ahead of time by ticket and do not pay the proceeds to the
slot's producer. `[INFERRED]` I did not read any of the three proposals; this subsection is thin.

### 7.4 Multiple concurrent proposers as an auction mechanism

Garimidi, Neu and Resnick argue that the applications people want to run on chain "are best
understood through the lens of auction theory", and that "Three properties of single-proposer
blockchains make running an auction in a single slot difficult: 1. The proposer can censor bids.
2. The proposer can see other bids and change his own bid based on that. 3. The proposer has a
latency advantage compared to other bidders." Their requirement is "two key properties of the
underlying consensus protocol: selective-censorship resistance and hiding" `[READ
~/paperbin/2025-garimidi-neu-resnick-multiple-concurrent-proposers-why-and-how-2509.23984.txt
abstract and lines 35-103]`. The quantitative version of property 1 is Fox, Pai, Resnick: with one
proposer, "As the number of bidders n in a single block auction increases, the probability that the
winner is not the adversary, and the economic efficiency of the auction, both decrease"; several
proposers raise the bribe needed to censor `[READ abstract, arXiv 2301.13321; the multi-proposer
remedy is RECALL]`. L16 §8 and prior-art E give the protocols (the MCP paper, Cadence,
Constellation).

**Economics.** `[INFERRED]` With k includers per slot a censor must bribe all k, so the cost of
censoring a transaction is about k times its tip. Costs: duplicate transactions across proposers
(who pays for the duplicates?), a rule for merging k lists into one order (which reintroduces an
ordering policy: by fee, by hash, by proposer rank), and fee splitting among includers. Sui's rule
"a gas price of n times the reference price pays for n submissions" (§2.2) is the one deployed
answer to duplicate pricing. **Under sealing and no staking** this is the design family that fits
best: it needs known includers, not a token, and its hiding requirement is what pqois already
plans. Pain in practice: none measured yet; Constellation is a proposal and Cadence a paper (L16
§8, §9).

### 7.5 Priority fee as an application-level MEV tax

"If we know that the block is being constructed through competitive priority ordering, then we have
one universal signal for the amount of MEV in the transaction: the priority fee." A contract charges
"its own fee as some increasing function of it", for example 99 times the proposer's priority fee,
and so captures 99% of what searchers would have bid `[SEARCH
paradigm.xyz/writing/priority-is-all-you-need, Robinson and White, 2024]`. Requirements: the block
must be ordered strictly by priority fee, with no way to buy position otherwise; the post says this
is the default of OP Stack sequencers. Unichain enforces priority ordering in a TEE (L16 §13).
**Under sealing:** the tax needs the priority fee visible to the contract at execution, which is
fine (the envelope is public by then), and needs bidders to *know what they are bidding for*, which
they do for state-based opportunities (liquidations, arbitrage against a stale pool) but not for
back-running a sealed user trade. It also requires the application to be named in the clear if
ordering is local. `[INFERRED]` Post-quantum: no cryptography.

### 7.6 Express lanes

Timeboost (L16 §12): a sealed-bid second-price auction each minute for a 200 ms head start.
Measured outcome in §6.4: three winners, 30% reverts, falling revenue. The pain is partly inherent
(one winner per round is a monopoly by construction; the paper documents resale as the way others
get access) and partly implementation (per-round billing; a trusted auctioneer). The strongest
version would auction per transaction or per batch and seal the bids; I found no deployment of
that. `[INFERRED]`

### 7.7 Batch auctions and frequent batch clearing

**Idea.** Collect orders for an interval, clear them at one price per pair; order within the batch
does not matter, so there is nothing to buy `[RECALL: Budish, Cramton, Shim 2015; the flow-trading
papers by Budish, Cramton, Kyle, Lee, Malec are in paperbin and were not read]`.
- **CoW Protocol** (application on Ethereum). An auction "is a snapshot of eligible orders offered
  to solvers for a limited solving window"; solvers bid solutions; each solution must respect
  "Uniform Directional Clearing Prices (UDCP): all orders trading the same tokens in the same
  direction must receive the same price" `[SEARCH docs.cow.fi, "fair combinatorial auction" and
  "competition rules"]`. Value moves to the solver competition, which is itself concentrated
  `[RECALL; no 2026 data found]`.
- **Penumbra**: sealed-bid batch swaps per block (L16 §5).
- **Who extracts.** Nobody inside the batch. What remains is the boundary: whoever decides which
  orders make this batch and which the next has a last-look option, and solvers with private
  liquidity win the solving rent. `[INFERRED]`
- **Under sealing.** This is the best fit: L16 §22 lesson 1 concludes that slot-keyed release is
  right exactly where "everything sealed to the slot is meant to open together". A chain that
  orders first and executes later can make *the ordered batch* the clearing unit for any
  application that asks for it. Post-quantum: no extra cryptography beyond the seal.

### 7.8 Protocol-level cancel priority (Hyperliquid) and maker lanes

"the mempool and consensus logic are semantically aware of transactions that interact with HyperCore
order books. Within a block, actions are sorted within each consensus batch ... as 1. Actions that
do not send GTC or IOC orders to any book 2. Cancels 3. Actions that send at least one GTC or IOC"
`[SEARCH hyperliquid.gitbook.io/hyperliquid-docs/hypercore/order-book]`. Cancels and post-only
orders run before taking orders, so a maker's cancel beats a taker's attempt to hit a stale quote in
the same batch. BAM's "maker priority" lane on Solana is the same idea, with enrolment managed by
Jito (L16 §8). **Who gains:** makers, and through tighter quotes, ordinary takers; latency
arbitrageurs lose. **Requirement:** the validator must know the action type before ordering. Under
sealing that means a type tag in the clear envelope, one bit of leak per transaction, or doing the
sort *after* release and before execution, which costs nothing in privacy. `[INFERRED]` The second
form is available to any order-then-execute chain: the deterministic executor may reorder within an
ordered batch by a public rule.

### 7.9 Order-flow auctions and private channels

Users send transactions to a trusted party that shows them (in whole or in part) to searchers who
bid for the right to back-run, with a refund to the user: MEV-Share, MEV Blocker, BuilderNet
refunds (L16 §7) `[RECALL for the first two]`. Jito's co-founder is reported as saying order-flow
auctions "are effectively private mempools" driving an increase in sandwiching `[SEARCH, news
headline]`. Measured leakage in §6.2 and §6.3. The Flashbots SoK cited in L16 §7 makes the opposite
point: sealing "suppress[es] ... the same-block auction mechanisms that return value to users". Both
are true: an order-flow auction returns value by exposing the order, and a seal protects the order
by forgoing the refund. `[INFERRED]`

---

## 8. Fair ordering

**Idea.** Add to consensus a property on the *order*: if enough validators received transaction a
before b, then a is output no later than b.

**Protocols.**
- **Aequitas** (Kelkar, Zhang, Goldfeder, Juels, 2020): first formal definitions of order-fairness
  and the first protocols achieving it, in synchronous and asynchronous models `[READ abstract,
  dl/eprint-2020-269.txt]`. Communication O(n^3) and only a weak liveness property, per the Themis
  paper `[READ dl/eprint-2021-1465.txt introduction]`.
- **Themis** (Kelkar, Deb, Long, Juels, Kannan, 2021): "fair ordering of transactions into
  (permissioned) Byzantine consensus protocols with at most f faulty nodes among n >= 4f + 1",
  standard liveness, "the strongest notion of fair ordering proposed to date" `[READ abstract]`.
- **Wendy** (Kursawe, 2020): "one of the more intuitive definitions of fairness is impossible to
  achieve"; a low-overhead add-on to an existing chain that can be applied "only for a subset of the
  transactions, and thus run several independent fair markets on the same chain" `[READ abstract,
  dl/eprint-2020-885.txt]`.
- **Pompe** (Zhang et al., OSDI 2020): validators assign timestamps and the median fixes the order
  `[RECALL; not read]`.
- **Quick order fairness** (Cachin, Micic, Steinhauer, Zanolini, 2021): "differential order
  fairness", optimal resilience n > 3f in asynchronous and eventually synchronous networks,
  "Previous solutions required there to be less than one fourth of faults", quadratic amortised
  messages per payload `[READ abstract, arXiv 2112.06615]`.
- A 2024 systematisation: "fair ordering costs 1.5 to 18 times the communication of vanilla
  consensus, and ordering computation varies by up to five orders" of magnitude `[SEARCH arXiv
  2411.09981]`.

**The Condorcet impossibility.** Receipt orders at different validators can be cyclic (a before b
at a majority, b before c, c before a), so no output order respects all majorities. Protocols
therefore output cycles as one unordered batch ("batch-order-fairness") `[READ abstract, arXiv
2306.15743, for the batch rule; the impossibility itself is in Aequitas and Wendy, READ abstracts]`.

**Attacks.** Vafadar and Khabbazian: an adversary "can indeed impose a Condorcet cycle by submitting
as few as two otherwise legitimate transactions", "even when all the nodes in the system behave
honestly", and can "trap" transactions sent at significantly different times inside the cycle,
after which the protocol says nothing about their relative order `[READ abstract, arXiv
2306.15743]`. Separately, receive-order is a property of the network: whoever is physically closest
to a quorum wins, so fairness converts ordering rent into co-location rent. Tron's measured
experience with first-come-first-served (§6.4) is the single-sequencer version of that. `[INFERRED]`

**Timestamp and delay schemes.** Hedera's hashgraph orders by the median of the times at which
nodes first received a transaction `[RECALL]`, which is the Pompe idea in production on a
permissioned network. Chainlink FSS proposed order-fair sequencing by an oracle committee (L16
§15). Verifiable-delay approaches (seal for a fixed time so nobody can react) amount to delay or
timelock encryption; L16 §19 covers drand's timelock, and release timing is in
`~/dev/dregg-winter-workshop/docs/papers/consensus-release/lanes/L19-timing-bribery/report.md`. I did not research VDF-based ordering separately; thin.

**Deployment.** I found no production deployment of Aequitas, Themis or quick order fairness
`[SEARCH, one query; not a thorough check]`.

**Under sealing.** Receive-order fairness on ciphertexts is well defined and loses its main
attacker (nobody can choose what to front-run), which leaves it as a pure latency rule. The
stronger protocols need n >= 4f+1, which conflicts with pqois's n >= 3f+1; quick order fairness
does not. **Post-quantum:** these protocols use signatures and broadcast only; nothing
pairing-specific. Their extra messages are signed, which is the expensive part post-quantum
(prior-art F).

---

## 9. What a post-quantum chain changes

### 9.1 The arithmetic

Signature and public-key sizes are `[RECALL]` from FIPS 204, FIPS 205 and the Falcon specification.
The ML-DSA-65 and Falcon-512 signature sizes agree with
`~/dev/pqois/docs/prior-art/F-lit-pq-certificates-accountability.md` lines 128-129; the
rest I did not recheck:

| Scheme | signature (bytes) | public key (bytes) | sig + pk | ratio to ECDSA sig (65 B) |
|---|---|---|---|---|
| ECDSA secp256k1 (Ethereum) | 65 | recovered | 65 | 1 |
| Ed25519 (Solana) | 64 | 32 | 96 | 1.5 |
| Falcon-512 | 666 | 897 | 1,563 | 24 |
| ML-DSA-44 | 2,420 | 1,312 | 3,732 | 57 |
| ML-DSA-65 | 3,309 | 1,952 | 5,261 | 81 |
| SLH-DSA-128s | 7,856 | 32 | 7,888 | 121 |
| SLH-DSA-128f | 17,088 | 32 | 17,120 | 263 |
| leanXMSS (Keccak instance) | 2,404 | 40 (per EIP-8483) | 2,444 | 38 |

(leanXMSS size from prior-art F line 133; the 40-byte key from `[READ dl/eips/eip-8483.md]`.)

A plain Ethereum transfer is about 110 bytes in total `[RECALL]`. With ML-DSA-44 and the key sent
each time it is about 3,800 bytes: the signature material is 98% of the transaction. `[INFERRED]`

Priced under existing rules:
- **Ethereum.** The calldata floor is 10/40 gas per byte today (EIP-7623, Final) and becomes 64 gas
  per byte in Glamsterdam (EIP-7976, Last Call) `[READ dl/eips/eip-7976.md abstract]`. If a
  2,420-byte signature were charged as calldata at 64 gas per byte it would cost 154,880 gas, 7.4
  times the 21,000 gas of a whole transfer; with the public key, 238,848 gas, 11.4 times.
  `[INFERRED arithmetic]` Ethereum's path is EIP-8141 frame transactions plus registered
  post-quantum keys (Hegotá) `[READ status and EIP-8483 abstract only]`; how it prices signature
  bytes I did not read.
- **Solana.** The base fee is per signature, flat, and the packet limit is 1,232 bytes `[RECALL]`:
  one ML-DSA-44 signature does not fit. SIMD-0742 (Draft) raises the v1 limit to 8,192 bytes
  `[READ]`, enough for one ML-DSA-44 signature with key and little else.
- **Hedera.** Charges per signature and per byte above 1,024 included bytes `[READ
  dl/hedera-fee.txt]`. One ML-DSA-44 signature exceeds the included allowance by itself.
- **Bandwidth.** At 1,000 transactions per second, ML-DSA-44 signature material alone is 3.7 MB/s,
  about 320 GB per day, before any payload. `[INFERRED arithmetic]`

### 9.2 What follows for fee design

`[INFERRED]`
1. **Bytes must be their own priced dimension**, with a reserve price (the blob lesson, §1.2), or
   signatures will be the resource that sets capacity while the fee tracks something else.
2. **Aggregation changes who pays.** Prior-art F records ML-DSA-44 aggregate proofs of about 106 to
   108 kB for 256 to 1,024 signatures and Falcon aggregates of 61.8 KiB for 1,000 signatures (lines
   100-108). If the block producer aggregates, per-transaction signature bytes on chain fall from
   thousands to about a hundred, and the cost moves to prover time (0.13 to 0.65 s per batch in
   those tables), which then needs to be paid for. That is a second producer cost with economies of
   scale, the thing that concentrated builders.
3. **Omission.** A long-lived account can register a key once and authenticate later transactions
   by a hash chain, a MAC under a session key established with the validators, or a hash-based
   one-time signature. Ethereum's EIP-8483 registration is a step of that shape for validators and
   builders. A sealed transaction makes this easier: the authenticator is inside the ciphertext
   and only needs to be checked after release, by the executor, so it need not be publicly
   verifiable before ordering. What must be publicly checkable before ordering is the fee envelope,
   and that can be a prepaid ticket (§3.5) with no signature at all.
4. **Flat per-signature fees are wrong by a factor of 24 to 263** depending on the scheme. Price
   signature bytes and verification time, not signature count.
5. **Anonymous admission tokens cost about 100 kB post-quantum** (§3.5), which is about 27 times an
   ML-DSA-44 signature with its key. If tickets are to hide the payer, the ticket is the largest object in the
   transaction.

---

## 10. Options table

| Approach | Systems | Cost | What it buys | Pain observed | PQ status |
|---|---|---|---|---|---|
| Pay-as-bid auction | Bitcoin; any tip auction during spikes | none | simplicity; credible (first-price is the credible one-round auction) | not truthful; fee volatility; fees 0.67% of Bitcoin miner revenue (Oct 2026) | n/a |
| Burned base fee + tip (EIP-1559) | Ethereum, Avalanche, NEAR, Monad | one header field | predictable price off-peak; MMIC and OCA-proof | first-price fallback in spikes; tip carries MEV | n/a |
| Second fee dimension with own controller | Ethereum blobs | one more header field; packing is a knapsack | independent pricing of data | 1-wei floor in 49% of Pectra-era blocks; needed a reserve price | controller n/a; blobs use KZG (pairings) |
| Unified fee vector | EIP-7706 (Stagnant), EIP-7999 (Draft) | wallet and builder complexity | O(1/sqrt(T)) regret per resource | not shipped | n/a |
| Validator-quoted epoch price + storage fund | Sui | a weighting of validators | day-long posted price; storage prepaid | cannot ration spikes; needs a second mechanism | n/a |
| Fixed fee in dollars + throttles | Hedera; Aptos floor; XRPL minimum | an exchange-rate oracle | predictability | rationing by arrival under load | n/a; Hedera already prices bytes and signatures |
| Dollar-clamped base fee in a stablecoin | Tempo, Arc | issuer dependence; conversion pool | no native token needed; operators paid in stable value | Tempo conversion pool ran dry 9 Nov 2026 | n/a |
| Per-account scheduler priority | Solana | declared write sets; leader discretion | median fee insulated from hot spots | ingress spam unpriced (Apr 2024); depends on Jito (Jan 2025) | n/a; packet too small for PQ signatures |
| Per-object budget after ordering | Sui | declared shared objects; cancellations | deterministic, not at proposer's discretion | cancelled transactions | n/a |
| Charge on gas limit, pre-charged | Monad, Tempo | users overpay unused gas (Monad) or wait for refund (Tempo) | fee solvency under order-then-execute | Monad: three design bugs found in proof (prior-art D2 §6) | n/a |
| Resource staking | Tron, EOS | stakes the native token | zero marginal fee | capacity rental markets; burn falls as staking share rises (Tron 90% staked energy) | n/a |
| Application pays | ICP | app must rate-limit callers | zero fee for users | canister drain | n/a |
| Sponsor or paymaster | Tempo, Plasma, ERC-4337, Solana fee payer | sponsor's own admission rule | zero fee for users; natural clear envelope for sealed payloads | sponsor is a quota authority | signature of sponsor is PQ-sized |
| Feeless with allowance or work | IOTA 2.0 (abandoned), Nano | spam exposure | no fee | Nano spam March 2021; IOTA replaced it by fees | Nano PoW n/a |
| Anonymous rate-limit tokens | RLN (Waku, testnet as of Aug 2024), Privacy Pass (off chain) | issuer or membership set; proof per message | admission without identity | not deployed on a ledger at scale | deployed forms not PQ; PQ token 85-175 kB, 20-30 ms verify |
| Proposer-builder separation | MEV-Boost; EIP-7732 (Glamsterdam) | relays or a second committee | unsophisticated proposers | one builder > 50%; $20M relay loss 2023; free option 0.82% to 6% of blocks | BLS today; leanXMSS registration drafted |
| Inclusion lists | EIP-7805 (Draft, declined for Hegotá) | a per-slot committee | bounds censorship | not shipped | signatures only |
| Multiple concurrent proposers | Constellation (proposal), Cadence (paper) | duplicates; merge rule; needs hiding | censorship cost times k; in-slot auctions | none measured | hiding is the hard part (L16 §8, §9) |
| MEV burn, execution tickets, APS | research | protocol auction | proposer does not keep slot value | not shipped | n/a |
| MEV tax via priority fee | OP Stack priority ordering; Unichain | strict priority ordering | application captures its own MEV | I found no measurement | n/a |
| Express lane auction | Arbitrum Timeboost | trusted auctioneer | treasury revenue; fewer latency races | three winners 99.74%; 30% reverts; falling revenue | n/a |
| Batch auction | CoW, Penumbra | batch latency; solver set | no intra-batch ordering rent | solver concentration `[RECALL]` | n/a beyond the seal |
| Cancel or maker priority | Hyperliquid; BAM maker lane | type-aware ordering | stale-quote sniping reduced | maker enrolment is a gatekeeper (BAM) | n/a |
| Order-flow auction | MEV-Share, MEV Blocker, BuilderNet | trusted intermediary or TEE | refunds to users | 30,607 (Ethereum) and 28.0M (Solana) protected-flow sandwiches | TEE attestation not PQ (L16 §7) |
| Receive-order fairness | Themis, Aequitas, Pompe, Wendy, quick order fairness; Hedera's median timestamp | 1.5 to 18 times communication; n >= 4f+1 for the strongest | no discretionary order | Condorcet attack with two transactions; latency race; no production deployment found | signatures only, but more of them |

---

## 11. Open variables for pqois

Each lists the options most worth keeping open and what would decide. No winner is picked.

**V1. What is priced.**
- (a) One base fee on a declared gas limit, charged in full (Monad's rule).
- (b) Two or three dimensions from the start: bytes, declared execution limit, new state. Each with
  a reserve price.
- (c) A fixed schedule per transaction class with included allowances (Hedera's shape).
- *What would decide:* a byte budget for a typical pqois transaction under the chosen signature
  scheme (§9.1). If signature bytes exceed, say, 80% of the transaction, (a) misprices the binding
  resource. Also whether the object list is declared outside the seal: if not, no per-object
  dimension is possible.

**V2. How the price moves.**
- (a) EIP-1559-style controller with floor and cap (Tempo), possibly smoothed (Arc, Monad).
- (b) A posted price fixed per epoch by the validators (Sui), with tickets as the rationing device.
- (c) A governance-set fixed price with throttles.
- *What would decide:* whether demand for sealed blockspace is elastic. The blob market shows what
  a controller does with inelastic demand below target (§1.2). A simulation with a stated demand
  model, and a decision on the unit of account (V4), would settle it.

**V3. Admission of sealed transactions (the ticketed lane).**
- (a) Clear fee envelope signed by the payer or a sponsor, pre-charged at ordering (prior-art §5.5;
  Tempo's rule §3.1).
- (b) Prepaid vouchers bought in the clear in an earlier block and spent by a hash preimage: no
  signature in the envelope, unlinkable only weakly.
- (c) Anonymous rate-limit tokens (RLN or Privacy Pass style) with a hash-based proof: hides the
  payer, costs about 100 kB per transaction today.
- *What would decide:* whether payer unlinkability is a requirement at this layer or is delegated
  to the anonymity layer (L24); the measured size of a hash-based membership proof at the intended
  set size; and prior-art's warning that a pre-ordering admission step should be folded into
  consensus blocks. Chung-Shi-Wu Theorem 1.6 is the theoretical support for (a) and (b) with random
  or first-come selection; Theorem 1.7 bounds what any of them can claim.

**V4. Unit of account and who is paid.**
- (a) A stable external asset paid to operators from fees (Tempo, Arc): no native token at all.
- (b) A native fee token that is burned, with operators paid a salary in a stable unit from a
  treasury (Hedera, ICP shape).
- (c) No payment; operators are parties who need the chain (XRPL).
- *What would decide:* the membership model from landscape piece 01. (a) and (c) exist only with
  permissioned sets of tens of validators. (a) imports an issuer who can freeze the fee asset. (b)
  needs a native asset with value, which is close to what the no-staking ruling avoids, though
  burning is not staking. Any option that pays the *block's own producer* from that block's bids
  reopens the collusion that Chung-Shi Theorem 1.4 rules out; pooling across blocks avoids it.

**V5. Order within an ordered batch.**
- (a) Proposer order as received (cheapest; a latency race on ciphertexts).
- (b) A deterministic public rule applied after release and before execution: by clear priority
  fee, then cancels before takes, then a hash tiebreak (§7.5, §7.8).
- (c) Batch clearing for applications that opt in, with the ordered batch as the clearing unit
  (§7.7).
- *What would decide:* whether the envelope carries a priority field at all. A visible bid leaks
  the sender's valuation and invites the MEV-tax pattern; no bid means rationing by arrival. (b)
  and (c) can coexist. An analysis of what a validator can still extract with only envelopes
  visible (L16 §22 cites 23.7 times uniform guessing from metadata) would decide how much (b) is
  worth.

**V6. Inclusion guarantees.**
- (a) Several concurrent includers per slot with a merge rule (§7.4).
- (b) A per-slot inclusion-list committee over envelopes (§7.2).
- (c) Rotating single proposer with a bounded-delay rule and evidence of exclusion.
- *What would decide:* the consensus choice (prior-art E). Under sealing, exclusion by envelope is
  the remaining censorship lever, so this variable is more important for pqois than for a clear
  chain. (a) requires hiding of proposals, which pqois plans; it also needs a duplicate-pricing
  rule (Sui's n-times rule is the one deployed).

**V7. Whether to sell any ordering right.**
- (a) Never: no express lane, no first position.
- (b) Sell a time advantage by ticket in advance, proceeds not to the slot's producer (§7.3).
- *What would decide:* how much CEX-DEX-style arbitrage the chain expects. That MEV survives
  sealing (§6.5) and will be competed for by latency if nothing is sold. Timeboost's record (three
  winners, 30% reverts) is the evidence against (b) in its per-round form.

**V8. Spam floor.**
- (a) A minimum fee high enough to make probing unprofitable (the remedy that worked on Base and
  Arbitrum, §6.4).
- (b) Charge the full declared limit even on failure or no-op (prior-art §1 item 4b).
- (c) Quotas per ticket holder.
- *What would decide:* these are complementary. The open point is the level: the spam paper's model
  gives equilibrium spam as a function of block capacity and minimum price, and could be applied to
  pqois's planned capacity.

**V9. Fair ordering.**
- (a) None; rely on sealing plus V5(b).
- (b) Differential order fairness on ciphertexts (n > 3f, quadratic messages).
- *What would decide:* whether latency races on ciphertexts are judged a problem. Themis-class
  protocols need n >= 4f+1 and conflict with the n >= 3f+1 working direction.

---

## 12. What I did not read

Meant to read and did not:
- EIP-7732 and EIP-7805 texts beyond their status lines (L16 read them); EIP-8141 (171 kB); the
  ACP-176 text; Aptos, NEAR and Stellar fee documents; the Hedera HIPs 1261, 1313 and 1064
  themselves (I read the docs page that summarises 1261).
- The bodies of every paper marked `[READ abstract]`. In particular the proofs and exact conditions
  in Roughgarden (2106.01340), Bahrani-Garimidi-Roughgarden beyond the theorem headers, and the
  three credible-auction papers beyond abstracts.
- MEV burn, execution tickets and attester-proposer separation proposals (titles only).
- Budish-Cramton-Shim and the flow-trading papers in paperbin; Bahrani-Durvasula (2411.11789);
  the Decentralized Commitment Devices paper (2311.07815).
- Pompe; the fair-ordering SoK (arXiv 2411.09981) beyond one excerpt.
- The CCAF report on Bitcoin's security budget (excerpt only).
- Sei's fee design; Sui SIP-45 text; the Tempo "blockspace" page that defines its two lanes (the
  page did not render to text).
- Any 2026 measurement of Ethereum proposer timing games.
- A primary total for Ethereum MEV by kind in 2026 (no dashboard such as libmev or EigenPhi was
  opened).

Left at `[RECALL]`: EIP-1559 burn and tip split; MMIC and OCA definitions; why Solana changed the
priority-fee burn; April 2024 Solana packet drops; Jito mempool closure date; EOS history; ICP
node-provider payment and canister-drain failure; Aptos and Avalanche burns; Stellar; RLN's proof
system; Privacy Pass token types; signature sizes other than ML-DSA-65 and Falcon-512; Ethereum
transfer size and Solana packet limit; Hedera throttles and median timestamps; the statement that
Ferreira-Weinberg bidders post collateral.

Left at `[SEARCH]`: all Solana fee and revenue figures (Coin Metrics, Messari, Helius, Blockworks);
the stakefish relay analysis; Tempo's 9 November 2026 pool incident and validator list; Arc and
Tempo launch dates; Plasma's quota; Tron's 2026 figures; the Flashbots spam figures; Timeboost
revenue; Hyperliquid's ordering rule; CoW's rules; the MEV-tax post; NEAR's protocol version 87
change; IOTA's reasons for abandoning Mana; Nano's 2021 attack; DeezNode and the delegation
blacklist (news only).

Thin: §2.3 (Monad and Sei local markets), §3.2 EOS, §7.3, §8 on VDF and timestamp schemes, timing
games in §4.1, MEV sizes by kind in §6.2.

Unresolved: SIMD-0286 is marked Activated with a 100M block limit while SIMD-0698 (Draft, October
2026) has the same title. The Sui docs page gives a 99.99% storage rebate where I remembered 99%.

## 13. Files

Written:
- `~/dev/pqois/docs/landscape/06-fees-mev-ordering.md` (this file).

Scratch, all under `<scratch>`:
- `absfetch.py`, `pagetext.py` (small fetch helpers).
- `dl/eips/eip-{1559,2780,4844,7623,7691,7701,7702,7706,7732,7773,7778,7805,7886,7892,7918,7928,7976,7981,7999,8037,8081,8115,8141,8483}.md`
- `dl/simd/` (13 SIMD files: 0096, 0123, 0191, 0256, 0286, 0290, 0306, 0326, 0357, 0550, 0553, 0698, 0742) and `dl/simd-list.txt`.
- `dl/eprint-2020-269.txt`, `dl/eprint-2020-885.txt`, `dl/eprint-2021-1465.txt`, `dl/eprint-2021-1474.txt`, `dl/eprint-2022-1294.txt`, `dl/eprint-2023-414.txt` (pdftotext of mirror copies).
- `dl/arxiv-2610.16588.html`, `dl/arxiv-2610.16588.txt`, `dl/relayscan.html`.
- `dl/tempo-fees.txt`, `dl/tempo-basefee.txt`, `dl/tempo-blockspace.txt`, `dl/arc-fee.txt`, `dl/arc-gas.txt`, `dl/hedera-fee.txt`, `dl/sui-lfm.txt`, `dl/sui-gas.txt`, `dl/monad-gas.txt`.

Added to paperbin: nothing. Appended to WANTED.md: nothing (every ePrint paper I needed was in the
mirror).
