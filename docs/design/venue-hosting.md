# Where the sealed-bid batch venue could live, and who would have to run it

2026-12-21/22. Analysis lane. Nothing here is built, deployed or run on any chain. The arithmetic is in `scripts/venue-hosting/venue_costs.py` with its output `venue_costs.out`. It is a model with named constants, not a measurement of any deployment.

**Revised 22 December 2026, later the same day.** Mask tickets (F4) are now built, and a reservation receipt covers a whole block of requests. The first version estimated F4 at 100 B and left the receipts out of every fee. All tables below now count, per batch, the reservation requests, one receipt, the orders in their cells, and the result. "FR-rs" for these numbers is its section on mask tickets.

## The brief

ember: "it sounds like we should be thinking about what chain would host our sealed-bid batch venue cheapest". Then, while this lane was running: "i don't really wanna operate any kinda infrastructure like that off-chain worker myself, that seems like .... tornado cash guy time".

So there are two questions. The first is the one asked: which chain, at what cost per batch. The second now comes first: **which options can exist with no operator under ember's control, and who would have to operate what in each.** This file does not give legal advice. It only makes the operator question explicit for each option.

## Tags

- `[READ src]`: I read it there in this lane.
- `[READ via X]`: a lane note I read cites it under its own READ tag. X is `integration.md` (IN), `landscape/06` (LS-06) or `landscape/08` (LS-08).
- `[RAN]`: I ran it. Live chain queries made 2026-12-22 around 04:00 UTC are in the script header. The rest is `venue_costs.out` §n.
- `[SNIPPET]`: a search result's text; I did not open the page.
- `[RECALL]`: from memory, unchecked.
- `[INFERRED]`: my own reasoning or arithmetic, checked by nobody else.

Names: n = 100 validators (committee members), f = 33, B = orders per batch, 256 price levels. "FR" is `pqtr/research/function-release/REPORT.md`. "FR-rs" is the Rust report beside it. "EF-A" is `pqtr/research/ef-mempool-a/REPORT.md`. "Tickets" is `pqtr/docs/reports/pqtr-tickets.md`. "Roundkey" is `pqtr/docs/reports/pqtr-roundkey.md`.

---

## 0. Answers in brief

1. **Function release needs a committee that works for every batch.** It is not a key holder that wakes up once. For 1,000 unit orders each batch has each of the 100 members send 256 to 430 kB of preprocessed values, 7 to 10 kB of posts over 9 to 29 rounds, and one 3.4 kB signature per round, and receive 1.3 MB from the traders over private channels [RAN FR-rs]. Whoever the members are, they run software that is online during every batch. "No operator under ember's control" is therefore possible. "No operator" is not, except in a demo (E). [INFERRED]
2. **Each trader cannot pick its own committee for one batch.** Construction A lets each sender name its own t of m, because each message opens alone. Function release computes one price over all orders, so every order in a batch must be shared to the same members. Participant choice moves up one level: a *market* is defined by its committee, and a trader chooses a market. Liquidity splits across committees. [INFERRED]
3. **On-chain bytes are set by the order format, not by the chain.** Owner-dealt shares in public (F1) are 279 kB per order: 27.9 MB per batch of 100 and 279 MB per batch of 1,000. That is about 10 and 104 blocks of Ethereum's whole blob capacity. On Celestia, 279 MB is about 24 seconds of every block. Mask tickets (F4), now built, are 922 B per order (request 142 B, cell 780 B, of which the order itself is 94 B). With them goes one receipt of 169 kB per block of requests plus 110 B per request: 1.2 MB in all for a batch of 1,000. Before, a batch of 1,000 was 448 MB, of which 169 MB was receipts, one per order. Private share delivery (F3) would be about 4.5 kB per order, all in. At those sizes every host below is cheap. **No public chain should carry F1.** [RAN §1, §3]
4. **Cheapest public host with settlement: a Solana program.** With F4, 1,000 orders cost about $0.09 of base fees when packed, or about $0.60 when each trader sends its own request and its own order. Finality is under a second, so the committee can release after the decision with no waiting. The cost is that Solana users are classical until ML-DSA-44 signers arrive (target February 2027). [RAN §3; READ via IN and qsag-lit §1]
5. **Ethereum L1 is also cheap now, but slower.** Gas is 0.084 gwei and a blob costs $0.0009 [RAN]. A batch costs $0.36–0.40, almost all of it the committee attestation (2.7 M gas). If the contract itself has to check the receipt, that is a second attestation of the same price per block of requests. Each order costs a trader about $0.007. The waiting is the problem: a decision means finality, about 13 minutes under Gasper [READ via EF-A §0.7]. Blob commitments are KZG, which uses pairings.
6. **Only a CometBFT chain can carry the openings on its votes.** With stock ABCI++, a release after the decision rides on the next height's vote extensions. The per-round two-layer key needs one CometBFT change: `RequestExtendVote` has no round field. The round is inside the signed `CanonicalVoteExtension`, but it is not passed to the application [READ cometbft `proto/tendermint/abci/types.proto` lines 177–193, `types/canonical.proto` lines 45–52]. Every such chain has validators, so someone operates them. The cost is not fees but operation: about $0.35–1.16 per batch for 100 hosted validators at one batch every 30 s. [INFERRED]
7. **Recommendation** (§6): build (E1), an in-browser simulation compiled to WASM with real cryptography and every role played locally. It needs no operator at all, and it demonstrates everything the protocol claims except independent trust and network timing. For a later live venue, use (A): an adminless contract on Solana, or on Ethereum with blobs, with orders as F4 or F3. Each market's committee would be independent parties named in that market, and ember runs none of them. (B) is worth it only if an existing CometBFT chain's validators adopt the venue as a module.

---

## 1. What the venue puts on a chain

Sources: FR §0, §7 and `numbers.out` §2–6; FR-rs (measured costs within 0.1 kB of the model); Tickets (cell sizes); EF-A (the private-delivery variant, `src/private.rs` module comment).

| Item | Size | Where it must be | Tag |
|---|---|---|---|
| Ticket reservation and cell (WOTS+C one-time signature, reservation) | 686 B per order | the host, which orders and admits it | [READ Tickets, measured table] |
| Order, F1: owner-dealt Shamir shares under ML-KEM-768 wraps | 278 kB per order (each member needs 2.78 kB of it) | anywhere members can fetch it with a commitment the host binds | [RAN `numbers.out` §2] |
| Order, F2: shared-matrix wraps | 188 kB | same | [RAN; design INFERRED in FR] |
| Order, F3: shares sent point to point under ML-KEM; 32 B per member plus a header in public | about 3.4 kB at n = 100 | public part on the host or a DA layer | [INFERRED: EF-A's private variant carried over. It is not designed for function release; the 32 B per member is what lets a member "show what it was dealt"] |
| Order, F4: mask tickets (owner publishes the difference to a random order) | 94 B (blocks 95 B): a 92 B header naming ticket and roster, and 2 or 3 B of order | host | [RAN FR-rs] |
| Reservation request | 142 B per order: reservation, funding reference, and a 32 B commitment to the owner's messages to the members | host | [RAN FR-rs] |
| Reservation receipt, 51 of 100 members | 168.9 kB per block that holds requests, plus 110 B per request: 279 kB for 1,000 requests in one block. Before: 169 kB per order | host | [RAN FR-rs; pqtr-sched `Receipt`] |
| Owner and members, private | the owner sends 131 kB (one ML-KEM ciphertext and path per member) and gets 2 kB | point to point, before the order is posted | [RAN FR-rs] |
| Validator posts | 9.8 kB per member at B = 1,000 with 2-bit digits, 6.6 kB with 4-bit; about 1.1 kB at B = 100 | on votes (B, D), or an off-chain broadcast plus optional DA (A, C) | [RAN FR-rs; B = 100 INFERRED from the same count] |
| Result: price, one padded fill per order, attestation | 2 B + 2 B·B + 2.2 kB (QUASI 67 of 100) | the host that settles | [INFERRED; QUASI size READ via IN §3.1] |
| Preprocessing, values | F4, unit orders: 256 kB per member per batch of 1,000 with 2-bit digits, 400 kB with 4-bit; blocks 693 kB and 1,017 kB. Signatures and paths add 66 to 76 kB | among members only | [RAN FR-rs] |

Three consequences [INFERRED]:
- **Requests should share blocks.** The receipt's 169 kB of signatures is per block of requests. 1,000 orders reserved in one block carry 279 B of receipt each; spread over ten blocks, 1.8 kB each. On a host with sub-second blocks the members should acknowledge an interval, not a block. Where the host's own validators are the acknowledgers (B, D), their commit certificate already says what the receipt says, and the receipt could be dropped; that is not built.
- **The host never has to check a share.** With F4 there is nothing about an order to check beyond its length and its signature: every string of the right length is a well-formed order. The host needs only (a) an order set it has *decided*, (b) the result and (c) evidence that enough members signed it. The cheapest proof of (c) on a foreign program is a QUASI list or a list of one-time signatures. A price alone, as one of 256 enumerated outcomes, can be released as 64-byte seeds (IN format P). The fills root is a digest, so it needs S or Q.
- **Settlement can leak what release hides.** FR hides side and size from the public. An escrow deposit in the clear shows both, or bounds them. A transparent host keeps release's privacy only if deposits are fixed-denomination notes or go through a shielded pool. FR §9 item 4 leaves this open, and it weighs more in the choice of host than bytes do.

## 2. Prices on 2026-12-22

[RAN; script header and §2]

| Resource | Price | Capacity that binds |
|---|---|---|
| Tokens | ETH $1,506; SOL $58.08; TIA $0.231; SUI $0.562 (coingecko) | |
| Ethereum gas | base fee median 0.077 gwei, tip 0.007 (1,024 blocks); 60 M gas limit | 16.78 M gas per transaction [READ via IN: EIP-7825] |
| Ethereum calldata | $5.06 per MB at the 40 gas/B floor; $8.10 per MB at 64 after Glamsterdam (target 26 Jan 2027 [SNIPPET via IN]) | about 1.5 MB per block if the whole block is calldata |
| Ethereum blobs | median 4.47 M wei per blob gas = **$0.0009 per blob**, $0.007 per MB. This is EIP-7918's reserve, 2¹³ × base fee [READ via LS-06 §1.2] | 21 blobs per block (usage ratio 0.238 = 5/21 median): 2.7 MB per 12 s |
| Celestia blobs | 0.004 utia/gas; 0.037–0.040 utia per byte on 130–160 kB PayForBlobs = **$0.0086 per MB** | `max_bytes` 32 MiB per block; 1,000 blocks in 2,873 s = 2.9 s blocks; app v11; validator keys `ed25519` only [RAN REST `consensus/v1/params`, `blocks`, `txs/block`] |
| EigenDA | 0.015 ETH per GB ($0.023 per MB). This is the docs' "initial" example; the live `pricePerSymbol` was not read | [SNIPPET docs.eigencloud.xyz payments] |
| Solana | 5,000 lamports per signature [RECALL] = $0.0003 per transaction; data in instructions $0.076 per MB at 4 KB transactions, $0.037 at 8 KB; account state is 6,960 lamports per byte, refundable, = $404 per MB locked [RECALL] | 4,096 B per v1 transaction now, 8,192 B January, 12,288 B February (draft) [READ qsag-lit §1]; bytes not priced (SIMD-0781 draft) |
| Sui | object storage 100 units/B [READ docs.sui.io gas-pricing] × 76 MIST [RECALL] = $4.27 per MB, 99.99% rebated on deletion [READ same]; pure arguments cost only computation, about $0.013 per MB | 128 kB per transaction [SNIPPET via IN] |
| Own CometBFT chain | no fee; 100 hosted validators at $300–1,000 a month = $0.35–1.16 per batch at one batch per 30 s | bandwidth per validator |

Ethereum gas this low is a fact of this week. The model is linear in gwei.

## 3. The options and their costs

Per-batch costs cover orders plus result; settlement is separate. They are base fees with priority fees ignored, rounded from `venue_costs.out` §3 [RAN]. *Operator* means who must run something that is online during every batch.

### (A) A contract or program on a general chain; the committee off chain

The contract holds tickets, the decided order set (or its root), the result and the escrow. It can be deployed with no admin key and no upgrade path. Each market names its committee. **Who operates:** the committee members of each market, which are independent third parties. A deployer acts once, and anyone can do that from published code. ember need run nothing. Somebody runs a front end, or nobody does and traders use a CLI or a static page. [INFERRED]

| Host | F4, B = 100 / 1,000 | F3, B = 100 / 1,000 | F1 | Per order (trader) | Decision → release | PQ posture today |
|---|---|---|---|---|---|---|
| **A-sol** Solana program, orders as instruction data | $0.02 / $0.09 packed; $0.07 / $0.60 one transaction per request and per order | $0.05 / $0.34 | $2 / $21 in fees, but 7k–73k transactions: hogs slots | $0.0003 (+ the same for the reservation) | Alpenglow finality, sub-second [RECALL], then 2–14 s off-chain release | users Ed25519; ML-DSA-44 typed signers and PQ finality votes target Feb 2027; Winternitz/XMSS program wallets today [READ qsag-lit §1] |
| **A-eth-blob** Ethereum L1 contract, orders in blobs, root and result in calldata | $0.36 / $0.38 (3 / 10 blobs) | $0.36 / $0.40 | $0.55 / $2.31, but 11 / 105 blocks of the entire blob capacity: infeasible | $0.007 in its own transaction ($0.010 after Glamsterdam) | finality about 13 min [READ via EF-A §0.7], then 5–14 s | users ECDSA; Hegotá frames with leanSPHINCS, EF favours Q1 2027 [READ qsag-lit §7]; blobs KZG (pairings); a contract can verify a one-time signature for about 77k gas [READ via IN §3.2] |
| **A-eth-cd** the same, orders in calldata | $1.72 / $6.43 (today), $2.55 / $10.08 (after Glamsterdam) | $3.37 / $23.0 | $1,413 per batch of 1,000; 186 blocks | as above | as above | as above |
| **A-sui** Sui package, orders as pure arguments | $0.007 / $0.019 | $0.010 / $0.06 | 221 / 2,182 transactions | $0.0017 | BFT finality under a second [RECALL] | **ML-DSA-65 user signatures live** (Dec 2026) and an SLH-DSA vault contract [READ via LS-08 §6]; validators moving to ML-DSA-44 |
| **A-eth+cel** Ethereum contract holds the root; orders on Celestia | $0.35 / $0.38 | $0.36 / $0.40 | $0.59 / $2.77; 279 MB is 24 s of all Celestia block space | $0.00007 on Celestia | the order set is decided on Celestia in 2.9 s. Settlement still waits for Ethereum to accept the root | Celestia validators Ed25519 [RAN]; its data-availability proofs are hash-based (namespaced Merkle trees with Reed–Solomon) [RECALL] |

Verification on the host [READ via IN §3.2; INFERRED for its application here]:
- A 67-of-100 QUASI attestation is 2.2 kB. It costs 2.7 M gas on Ethereum (about $0.34, most of A-eth's cost) or about 3.4 M compute units in three transactions on Solana.
- A list of one-time signatures is 81 kB: 3.3 M gas today and 5.2 M after Glamsterdam, or 22 Solana transactions now and 7 in February.
- The reservation receipt is 51 ML-DSA-65 signatures. No contract here can check it, so on (A) either it is data that members and traders check, or the acknowledgers sign the block of requests with a QUASI attestation instead: 2.2 kB plus 110 B per request, and the attestation's gas or compute per block of requests. The second is not built.
- On none of these hosts can a contract check ML-DSA directly. Ethereum declined an ML-DSA precompile for Glamsterdam, and EIP-8355 is a draft for Hegotá [READ via IN, qsag-lit §7]. Solana's ML-DSA is for transaction signers only.
- Dovetail-aggregated certificates are 106–116 kB, and no host has a verifier for them. They belong only in (B) or (D), as native code (24–25 ms).

Settlement (A): the host's native assets and its stablecoins. On Ethereum, a deposit costs about 108k gas and a claim against the fills root about 90k: about $0.01 each. On Solana, one transaction is $0.0003. Ethereum and Solana have the deepest USDC. The escrow leak in §1 applies to all of them. [RAN §4; INFERRED]

Release after decision: yes on every host in (A). The committee watches the host and starts its rounds once the host has decided the order set. Sui, Solana and Celestia decide in seconds; Ethereum needs finality. The two-layer key: no, because (A) cannot touch the host's votes. [INFERRED]

### (B) A CometBFT / Cosmos SDK chain whose validators are the committee

| | B1 new app-chain | B2 module on an existing CometBFT chain |
|---|---|---|
| Cost per batch | $0.35–1.16 for validator operation, any format; F1 is feasible only here and in (D): 279 MB per 30 s is 74 Mbit/s into each validator if gossiped whole, 0.75 Mbit/s if each member takes only its 2.8 MB | the host's fees; its validators carry the operating cost |
| Release | after the decision, on the next height's vote extensions with stock ABCI++. The two-layer key needs `round` passed to `ExtendVote`, a small CometBFT change [READ proto]. Extensions reach only the next proposer, which must put them in its block for anyone else to decode [READ `RequestExtendVote` and `ExtendedCommitInfo` comments in the same proto] | same, if the host chain upgrades |
| Latency | one opening per height: 29–87 s at 1–3 s heights with bisection, 17–51 s with the 4-way and 9–27 s with the 16-way search [INFERRED §5] | same |
| PQ posture | ML-DSA-65 consensus and account keys in CometBFT 0.40 and SDK 0.55. IBC cannot yet relay ML-DSA headers [SNIPPET via IN §2.3] | the host's choice |
| Settlement | assets must come in: IBC (classical), an issuer mint such as USDC on Noble [RECALL], or swaps [READ IN §6] | whatever the host already has. Penumbra's shielded pool and batch swaps are the closest fit [READ via LS-06 §7.7; RECALL for the pool] |
| **Who operates** | the validators. Somebody has to write the genesis file and recruit them, and that somebody is an operator in every sense of the constraint | the host's existing validators, who would opt in through the host's governance. ember operates nothing; the host community chooses |

### (C) A rollup with data elsewhere

An OP/Arbitrum-stack L2 posts its data to Ethereum blobs, which now cost $0.0009 each, so its fees for this venue would be near (A-eth-blob) minus the attestation, which becomes cheap L2 gas. A sovereign rollup on Celestia uses Celestia's 2.9 s decision for the order set. A based rollup lets Ethereum proposers sequence it, which removes the sequencer but keeps Ethereum's finality wait. [INFERRED; no L2 fee measured]

- Release after decision: the decision is the sequencer's (a trust assumption) or the L1's finality (minutes). The two-layer key is not possible.
- PQ posture: the rollup's proof system, usually pairing-based. BN254 "should now be treated as insecure" [READ via IN §2.3].
- Settlement: the canonical bridge, as trustworthy as that proof system.
- **Who operates:** a sequencer (unless based), a prover or fault-proof watchers, and the committee anyway. That is more operators than (A) and buys nothing the venue needs. [INFERRED]

### (D) A minimal custom chain (pqois-lite)

It costs the same as B1. It can do everything: the two-layer key natively, Dovetail or QUASI certificates verified natively, hash-based admission, and bytes priced as their own dimension with a reserve price (LS-06 §1.2's lesson). Assets come in through swaps and issuer-minted paper, with no canonical bridge [READ IN §0 item 6]. **Who operates:** its validators. It needs the most operators of any option. [INFERRED]

### (E) No live service

| | E1 in-browser simulation | E2 a recorded run on an ephemeral testnet |
|---|---|---|
| What it is | The Rust simulator (FR-rs: `Config::simulate`, checked preprocessing, both fill modes) compiled to WASM with the real KEM and signature code. One page plays 100 members, the traders and the chain. A visitor places orders, watches the posts, decodes the openings and injects up to 33 wrong or silent members. It is served as static files, or opened from disk | A private CometBFT network (B's module, ABCI++ extensions) or a local Solana/Ethereum devnet with (A)'s contract, run once with N nodes on our own machines, recorded (logs, blocks, byte counts, timings) and torn down. Public testnets (Sepolia, Solana devnet, Celestia Mocha) keep the record permanently and leave the contract deployed, so they are not "torn down" |
| Shows | the protocol end to end, with real cryptography and real message sizes. What the public, an owner at the price and f members actually see; the view-equals-function-of-price tests replayed live; fault tolerance; mutation runs. FR-rs ran a whole release of 1,000 orders in about 7 s in one process [READ FR-rs], so a browser can do it in tens of seconds [INFERRED; WASM slowdown not measured] | real consensus timing: rounds per height, vote-extension plumbing, block sizes; the costs in §3 measured instead of modelled |
| Does not show | independent operators, network latency, an adversary who controls real machines, incentives, settlement of real assets | independent operators, a WAN, real assets, adoption |
| **Who operates** | nobody. There is no server state | us, during the run only |
| Cost | $0 | machine time |

E1 also runs the tests that convince people, and it is the natural artefact to accompany the paper.

## 4. The operator question, all options together

[INFERRED]

| Option | Must run during every batch | Must act once | Can exist with nothing under ember's control? |
|---|---|---|---|
| E1 | nothing | publish static files (or not) | **yes** |
| E2 | our nodes, for the recorded run only | tear down | yes, after the run |
| A (any host) | each market's committee (third parties); optionally a front end | deploy an adminless contract, which anyone can do | **yes**, if independent parties choose to serve as committees |
| B2 | the existing chain's validators | that chain's governance adopts the module | **yes**, if a chain adopts it |
| B1, D | a validator set | genesis and recruitment | only if someone else launches it |
| C | sequencer (unless based), provers or watchers, committee | deploy the rollup | the most operator roles of all |

One variant removes the standing committee: **the traders of a batch are its members.** Each order earns a seat and the seated traders run the release, as in Bogetoft et al., but among the bidders. The chain is a bulletin board and an escrow, and nobody operates anything between batches. It fails at once to sybils: one trader with 34 orders reads the book. Seats would need an identity or a cost that orders do not have, and choosing seats by lottery is a sampled committee. So this variant is noted here, not recommended. [INFERRED]

## 5. Ranking

Cheapest: Celestia carries data most cheaply, but it cannot settle. Of the hosts that settle, A-sui and A-sol are cents per batch of 1,000 with F4 or F3, and A-eth-blob is about $0.40, dominated by the attestation. Best overall, weighing operators first, then latency, PQ posture and settlement:

1. **E1**: no operator and $0, and it shows everything except distributed trust.
2. **A-sol**: sub-second decision, cents per batch, deep USDC, PQ signers in February 2027. Weakness: today's users are Ed25519.
3. **A-sui**: about as cheap, with ML-DSA-65 users live today, but less stablecoin depth [RECALL].
4. **A-eth-blob**: cheap at today's gas, best for liquidity, but fills come about 13 minutes after the batch closes and blob commitments use pairings.
5. **B2**: the only route that carries openings on consensus votes and allows the two-layer key, provided an existing chain adopts it.
6. **B1 / D**: the only place F1 fits, and the most to operate.
7. **C**: adds operators and no capability.

## 6. Recommendation

- **Now:** build E1 from the existing Rust simulator. Every claim in FR is then something anyone can run, with no service behind it. If timing on real consensus matters, add an E2 recording on a private CometBFT network.
- **When a live venue is wanted:** use an adminless (A) contract on Solana, or on Ethereum with blobs, with orders in F4 or F3, never F1. Each market names its committee from independent parties, and traders choose a market. ember runs no node, relayer or front end. Settlement privacy (fixed-denomination notes or a shielded pool) is the open problem that decides whether a transparent host is acceptable at all.
- **If an existing CometBFT chain wants it** (one with a shielded pool is the best fit): B2, where the validators are the committee, the posts ride on votes and the two-layer key needs only the `round` patch.

## 7. What I did not do or check

- Kagi returned HTTP 429 for every query, so prices come from live RPC and REST queries (Ethereum `eth_feeHistory`, Celestia REST, coingecko), two web searches (Sui gas pricing, EigenDA pricing) and the notes cited.
- I did not read EigenDA's live on-chain price, Solana's current priority fees or block byte limit, or Aptos at all.
- I did not measure L2 fees, Sui's current storage price (I recalled 76 MIST), or how much stablecoin each host holds.
- Whether Alpenglow finality is live on mainnet I took from IN's table ("today"), not from a primary source.
- F3 for function release is not designed or built; its size is my estimate. F4 is built in a simulator (FR-rs), not on any host.
- Requests are assumed to fall in one block in the tables of §3. `venue_costs.out` also has ten blocks: 22 blobs on Ethereum, 720 packed transactions on Solana.
- The validator operating cost per month is a guess.
- No legal question is addressed.
