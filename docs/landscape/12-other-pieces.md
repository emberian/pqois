# 12. Pieces the ten-item list left out

2026-12-21. Written by the landscape lane itself, with a small number of searches; thinner than
files 01-11. Tags as in the other files: `[READ]` source text read, `[READ excerpt]` the
passage quoted by the search tool from the primary page and nothing more, `[SEARCH]` snippet
only, `[RECALL]` from memory and unchecked, `[INFERRED]`.

The ten pieces in the brief cover membership, consensus, execution, data, interop, fees,
privacy, post-quantum migration, governance and scale. A chain has more variables than that.
This file lists the ones that fell between lanes, gives the options for each, and says where a
neighbouring file already treats part of it.

## Answers in brief

| Piece | Options that exist | Post-quantum today | Why it matters to pqois |
|---|---|---|---|
| A. Randomness beacon | threshold-BLS (drand, Internet Computer, Sui, Aptos); per-validator VRF (Algorand); commit-reveal RANDAO; PVSS beacons; hash-based beacons (HashRand, Rubato, Silk); lattice PVSS | only the hash-based and lattice lines | pqois plans a beacon derived from released keys; these are the alternatives and the yardstick |
| B. Time | proposer timestamp inside validator-checked bounds; median of validator clocks; proof-of-history style sequential hashing; no wall clock at all | all hash-only or none | sealing "to a round" and fee or expiry rules need a notion of time |
| C. Oracles | third-party networks (push or pull); validators as the oracle (vote extensions); first-party publishers; TLS-attestation oracles; optimistic oracles | none found | a chain without a staked token cannot slash oracle reporters either |
| D. Transport and peer authentication | TLS 1.3 / QUIC / Noise with classical keys; hybrid ML-KEM key exchange; stake-weighted admission of connections | hybrid key exchange is shipping; authentication is still classical almost everywhere | signature-free consensus rests on authenticated channels |
| E. Validator operations | hardware floor, signer state, key custody, restart procedure | n/a | one-time hash-based vote keys make signer state safety-critical |
| F. The client edge (RPC, indexers, wallets) | hosted RPC; light clients; private retrieval | n/a | most users never touch a validator; concentration is measured |
| G. Mechanised verification | model checking of the protocol; deductive proof of the protocol; proof about the running code | n/a | ember already has a Lean safety proof of the engine; where that sits in the field |

## A. Randomness beacons

A beacon is used inside the protocol (leader and committee selection, a common coin for
asynchronous agreement) and exposed to applications (lotteries, games, sampling).

**Threshold-signature beacons.** The output is a hash of a unique threshold signature on the round
number. drand, the Internet Computer, Sui and Aptos all do this with pairings.
- Sui: "Validators run a distributed key generation (DKG) protocol and produce new randomness
  that a RandomnessStateUpdate system transaction records in the Random shared object at address
  0x8" `[READ excerpt, docs.sui.io/guides/developer/advanced/randomness-onchain]`.
- Aptos: before each epoch the old validators deal a weighted publicly verifiable secret sharing
  to the new set; once per block, after the block is final, validators multicast shares of a
  weighted verifiable random function and combine them at 50% of stake
  `[READ excerpt, Aptos Labs "Roll with Move"; paper ePrint 2024/198, title and abstract only]`.
- Cost: a distributed key generation per epoch or per membership change; one extra message round
  after finality. Buys: unbiasable, unpredictable until the threshold releases, compact, publicly
  verifiable. Not post-quantum (pairings).

**Per-validator VRF** (Algorand's sortition; Ouroboros Praos). Each validator's own key yields a
private lottery ticket. Cheap and non-interactive; a validator can bias slightly by withholding.
Elliptic-curve based. The 2025 survey "Quantum Disruption" names the VRF as Algorand's principal
quantum exposure `[READ excerpt, arXiv 2512.13333]`. See 02-consensus-scalable.md for what a
post-quantum VRF costs.

**Commit-reveal (RANDAO).** Each proposer mixes in a value it committed to earlier. No setup; the
last revealer has one bit of bias per slot by withholding. `[RECALL]` Ethereum studied adding a
verifiable delay function and has not shipped one.

**Secret-sharing beacons.** Table I of the Silk paper `[READ, ePrint 2026/2021, abstract,
introduction and Table I]` lines up sixteen protocols by network model, termination, quantum
security and cost. The classical ones (SCRAPE, HydRand, RandPiper, OptRand, GRandLine, Spurt,
Rondo, Dfinity) all rest on discrete-log or pairing assumptions. Three are marked post-quantum:

| Protocol | Network | Termination | Total bits per output | Per-node computation | Setup | Assumption |
|---|---|---|---|---|---|---|
| HashRand | asynchronous | Monte Carlo (may be inconsistent with small probability) | O(κ c n² log n) | O(n log n) hashes | secure channels | random oracle |
| Rubato | asynchronous | Las Vegas (no deterministic round bound) | O(κ n²) | O(n) light operations | authenticated channels | random oracle |
| Silk | partial synchrony | deterministic | O(κ n³) | O(n³) hashes | secure channels, PKI | random oracle plus quantum-secure signatures |

Silk measures 5.414 outputs per second with 121 replicas across eight AWS regions
`[READ, ePrint 2026/2021 abstract]`. A separate line builds the beacon from lattice-based
publicly verifiable secret sharing in the standard model with two rounds
`[READ abstract, arXiv 2505.07536]`.

**Strongest version of each idea.** Threshold signatures give the smallest, cheapest beacon and
have no post-quantum form with comparable cost. Hash-based secret sharing gives a post-quantum
beacon at n² to n³ bits per output. A beacon derived from threshold-release keys (the pqois
sketch) has the same message shape as a threshold-signature beacon: one share per validator
after finality; the prior-art report section 5.8 covers how it must degrade.

**Open variables for pqois.**
1. Source of protocol randomness: (a) the released round keys, (b) a hash-based secret-sharing
   beacon run beside consensus (Silk or Rubato style), (c) none, with round-robin or
   reputation-based leaders and no committee sampling. What decides: whether anything in the
   protocol needs unpredictability (sampled committees and sortition do, a fixed rotating leader
   does not), and whether the release shares are available in every round including empty ones.
2. Whether applications get randomness in the same block or the next one. Sui and Aptos both
   had to add rules so a transaction cannot observe the value and abort `[RECALL]`.

## B. Time

- **Proposer timestamp inside bounds.** Solana under Alpenglow: "the leader sets the timestamp
  for its block directly, within a range that depends on how much slot time has passed since the
  parent"; lower bound the parent's timestamp, upper bound the parent's plus twice the elapsed
  slot duration. "A dishonest leader can push the clock ahead, but only up to the bound, once, in
  its own block. It cannot move it backwards." The page states that before Alpenglow the value
  was the stake-weighted median of timestamps on vote transactions, and that vote transactions
  left the ledger `[READ excerpt, solana.com/upgrades/alpenglow]`.
- **Median of validator clocks.** Pre-Alpenglow Solana as above; `[RECALL]` Tendermint's original
  BFT time was a weighted median of precommit times and was replaced by proposer-based
  timestamps checked against local clocks.
- **Sequential-hash clock.** Solana's proof of history. Alpenglow removed tick entries from the
  ledger; pacing now comes from the voting protocol's timeouts `[READ excerpt, same page]`.
- **Bitcoin.** Miner timestamp, must exceed the median of the last eleven blocks `[RECALL]`.
- Post-quantum: nothing here needs public-key cryptography.

Open variable: whether pqois's ledger exposes wall-clock time at all, and if so whether a single
proposer may set it. With signature-free voting there are no signed vote timestamps to take a
median of, which is the same situation Solana reached after removing vote transactions
`[INFERRED]`.

## C. Oracles

The 2025 systematisation by Finkbeiner and Almashaqbeh classifies deployed and academic oracles
by capability, trust model and architecture; it reports oracles securing over 88 billion USD and
notes Pyth's move to a pull architecture `[READ, ePrint 2025/2106, abstract, introduction and
scattered passages of sections 3-5; not the tables in full]`.

| Approach | Systems | Who must be honest | Pain | PQ |
|---|---|---|---|---|
| Third-party network pushing signed medians on chain | Chainlink | a quorum of the network's nodes | cost per update; staleness | classical signatures |
| Pull: user posts a signed price with the transaction | Pyth, RedStone, Switchboard | publishers plus the attesting bridge | user chooses which fresh price to post | classical signatures |
| Validators are the oracle (vote extensions) | several Cosmos-SDK chains | two thirds of validator power | data is one height behind; if fewer than two thirds report, blocks continue with no price `[READ excerpt, Zellic audit of an oracle built on vote extensions]` | inherits the vote signature |
| TLS-attestation | DECO, TLSNotary, zkPass, Town Crier | a notary or enclave | TLS version support; enclave attacks | TLS itself is migrating; proofs are classical |
| Optimistic with disputes | UMA | one honest disputer within a window | delay; governance capture `[RECALL]` | n/a |

Many oracle designs lean on staking and slashing of reporters (the SoK's Table 4 lists them
`[READ, table caption only]`). Without a staked token, pqois would have the validators-as-oracle
route, first-party signed data, or none.

Open variable: whether pqois enshrines any external data path. The vote-extension route conflicts
with signature-free votes unless the data rides on the one signed message (COMMIT).

## D. Transport and peer authentication

- libp2p: a hybrid handshake `Noise_XXhfs_25519+MLKEM768_ChaChaPoly_SHA256` is specified in
  libp2p/specs pull request 727, opened 2026-07-06 and still open on 2026-12-10, with reference
  implementations in rust-libp2p (off by default) and js-libp2p. Its stated scope:
  "Auth stays classical (identity key signs the static key), only secrecy is hybridized"
  `[READ excerpt, github.com/libp2p/specs/pull/727 and issue 723]`.
- Go's standard TLS uses X25519MLKEM768 by default since Go 1.24 `[READ excerpt, js-libp2p
  discussion 3430]`.
- So in December 2026 the peer-to-peer layers of existing chains protect recorded traffic against
  later decryption at best, and peer identity is still an elliptic-curve signature `[INFERRED
  from the two items above]`.
- `[RECALL]` Solana admits QUIC connections in proportion to stake (stake-weighted quality of
  service). A chain without stake needs another rule for who may open connections to a leader
  (membership list for validators; tickets, fees or rate-limit tokens for users, see
  06-fees-mev-ordering.md).

Why this is a pqois variable: the signature-free Simplex family assumes authenticated pairwise
channels. Those channels need a post-quantum authenticated key exchange (ML-KEM plus ML-DSA or
hash-based identity keys, or KEM-based authentication), n(n-1)/2 sessions, and a rule for
re-keying when the roster changes. 10-scale-free.md treats the overlay; this is the cryptographic
handshake under it.

## E. Validator operations

Hardware floor, from the projects' own documentation:

| Chain | CPU | RAM | Disk | Network | Source |
|---|---|---|---|---|---|
| Solana (Agave) | 12 cores / 24 threads, 2.8 GHz+ | 256 GB or more | three NVMe drives (accounts 1 TB, ledger 1 TB, snapshots 500 GB) | staked node: 2 Gbit/s required, 10 Gbit/s recommended | `[READ excerpt, docs.anza.xyz/operations/requirements]` |
| Monad | 16 cores, 4.5 GHz+ base clock | 32 GB+ | 2 TB (state) + 500 GB | 300 Mbit/s validators, 100 Mbit/s full nodes | `[READ excerpt, docs.monad.xyz/node-ops/hardware-requirements]` |
| Sui | 24 physical cores | 128 GB | 4 TB NVMe | 1 Gbit/s | `[SEARCH, operator blog table citing Sui docs, accessed October 2026]` |
| Ethereum | 8+ cores | 64 GB | 4 TB NVMe | 25+ Mbit/s up | `[SEARCH, same table]` |

Agave's page adds that voting "can cost up to 1.1 SOL per day" `[READ excerpt]` (written for
vote transactions; Alpenglow removed them, so this line may be stale).

Signer state. On 2025-03-06 a validator using the
Horcrux threshold signer double-signed on Osmosis and was slashed 5%, about 75,000 OSMO; the cause
was a check-then-write race in the signer's state handling, present in every release since July
2023 `[READ excerpt, Horcrux advisory GHSA-6wxf-7784-62fp and the operator's write-up]`.

Relevance `[INFERRED]`: pqois's working direction uses one-time hash-based vote keys. A
double-sign with a one-time key is not only slashable evidence; it leaks key material. The
prior-art report (section 6, "Signer state") already says the vote log must be written before
sending. The Horcrux incident is the observed failure mode in a system where the stakes were
lower.

Open variables: the hardware floor pqois accepts (it bounds who can be a validator, see
01-sybil-membership.md); whether the signer is a separate small device with its own durable
counter; whether validator restarts are a protocol event.

## F. The client edge

A 2025 measurement of 383 applications that call JSON-RPC from their front ends found Infura
serving 47.5% and Alchemy 31.1% `[READ excerpt, arXiv 2506.03940, Table, data collected before
December 2024]`. So the party that sees which accounts a user reads, and can censor or misreport,
is usually one of two companies, whatever the validator set looks like.

Options: hosted RPC with no verification; a light client in the wallet that checks proofs
(05-light-clients-bridges-interop.md); private retrieval so the server does not learn the query
(the L24 lane's report); an RPC market with accountability (the cited paper's proposal, not
read beyond the abstract).

Open variable: whether pqois's design counts the read path as part of the protocol (proofs a
phone can check, a query-privacy story) or leaves it to operators as every large chain has.

## G. Mechanised verification

The 2026 systematisation of formal verification of consensus protocols `[READ, arXiv 2608.21935,
sections 1-4 skimmed, tables read]` records: Raft in Rocq (Verdi); PBFT in Rocq (Velisarios);
Chained HotStuff/LibraBFT in Agda; Casper FFG and CBC Casper in Rocq; Algorand in Rocq (safety
under a timing model); Stellar's protocol in Ivy and Isabelle/HOL (safety and liveness);
Tendermint in TLA+ with model checking, where TLC found a termination counterexample in Fastsync;
Ethereum's beacon chain reference implementation in Dafny. Its stated gap: proofs are about an
abstract model, "specification-implementation disconnects undermine real-world" guarantees, and
verified liveness is rare.

Two 2026 data points on what such work finds:
- A TLA+ model of Polkadot's BEEFY light-client protocol "find[s] that Polkadot's informal
  specification admits a deadlock, which our corrected specification avoids, as the
  implementation does" `[READ abstract, arXiv 2612.22346]`.
- A 2026 brief announcement on a faster Tendermint says of Alpenglow that its claim of a
  two-round commit while tolerating 20% Byzantine and 20% crash faults "has been refuted",
  citing the Hydrangea paper, and that end-to-end finality needs three rounds once dissemination
  is counted `[READ, arXiv 2608.13434, related-work paragraph only; the cited refutation was not
  read]`. File 02 does not cover this, and the prior-art E note
  lists Hydrangea among papers it did not read past the abstract; the refutation is a reading owed.

Where ember's work sits: the prior-art report (section 0) records a Lean proof of prefix
consistency for the executable Generic Simplex engine for every n >= 3f+1. In the SoK's terms
that is a deductive safety proof about an executable model, which few entries in its tables
have; liveness and the running replica's base case are still open there as they are in most of
the field.

## What I did not read

- No paper in this file was read in full. The beacon section rests on one paper's comparison
  table; HashRand, Rubato, Rondo and Spurt were not opened.
- Bitcoin, Ethereum and Tendermint time rules are from memory.
- The oracle section used one systematisation paper, partly read; no oracle incident was
  checked.
- Ethereum and Sui hardware figures come from an operator's table, not the projects' pages.
- Not covered at all: developer tooling and languages beyond what 03-state-execution.md says;
  naming and identity systems; wallet key recovery; on-chain storage of large files; chain
  analytics and compliance tooling; the economics of issuing a token at all.

## Files

- This file.
- Scratch: `<scratch>` (search
  outputs `s1.txt`-`s3.txt`; `dl/` holds arXiv 2608.21935, 2512.13333, 2608.13434 and text
  extracts of ePrint 2026/2021 and 2025/2106).
