# The L1 and L0 design space in December 2026, piece by piece, as open variables for pqois

2026-12-21. A survey; nothing was built, run or committed. Twelve files in this directory, one per
piece. This index gives, for each piece, a condensed options table, the open variables it leaves
for pqois with the two or three options most worth keeping open, and what would decide between
them. The full tables, sources and "what I did not read" lists are in the piece files.

ember's words that set the scope (2026-12-21): "the landscape survey only looked at encrypted
mempools? we were trying to survey all the other constructions and everything else as well...
every piece needs to be considered a variable as we continue doing more design & analysis."
On scale: "some approach that is deeply subquadratic ... the human brain pulls it off somehow",
"eventually we'd like to dissolve why chains are so expensive and how to attain better properties
in a scale-free manner".

| # | File | Piece |
|---|---|---|
| 1 | [01-sybil-membership.md](01-sybil-membership.md) | Who validates, without staking the chain's own token; legal position |
| 2 | [02-consensus-scalable.md](02-consensus-scalable.md) | Consensus and finality; subquadratic and sampling-based agreement |
| 3 | [03-state-execution.md](03-state-execution.md) | State and execution models, parallelism, state growth, accounts and keys |
| 4 | [04-data-availability.md](04-data-availability.md) | Block dissemination and data availability |
| 5 | [05-light-clients-bridges-interop.md](05-light-clients-bridges-interop.md) | Light clients, bridges, interoperability, failure history |
| 6 | [06-fees-mev-ordering.md](06-fees-mev-ordering.md) | Fees, MEV, ordering markets |
| 7 | [07-privacy.md](07-privacy.md) | Privacy after finality: what each design hides and leaks |
| 8 | [08-post-quantum-chains-migrations.md](08-post-quantum-chains-migrations.md) | Post-quantum chains and migrations |
| 9 | [09-governance-upgrades.md](09-governance-upgrades.md) | Governance, upgrades, emergencies |
| 10 | [10-scale-free.md](10-scale-free.md) | Why chains cost what they cost; gossip, overlays, dynamics, biological and local-trust mechanisms |
| 11 | [11-l0-shared-security-rollups.md](11-l0-shared-security-rollups.md) | Layer-0 and interchain architectures |
| 12 | [12-other-pieces.md](12-other-pieces.md) | Pieces the list left out: beacons, time, oracles, transport, operations, the client edge, mechanised proofs |

Already covered elsewhere and not redone: encrypted mempools and sealing
(`~/dev/dregg-winter-workshop/docs/papers/consensus-release/lanes/L16-landscape/report.md`),
consensus families, post-quantum votes, accountability, the owned/shared split, asynchronous
execution, membership mechanics (`~/dev/pqois/docs/prior-art/report.md` and its notes
D1, D2, E, F), the anonymity layer (`.../lanes/L24-anon-pir/report.md`), release timing
(`.../lanes/L19-timing-bribery/report.md`).

## How this was produced, and how far to trust it

Ten sub-lanes each wrote one or two files under one common brief
(`<scratch>`); the landscape
lane wrote file 12 and this index. Tags in every file: `[READ <source>, <where>]` the source text
was read; `[READ abstract]`; `[SEARCH]` a search snippet, page not opened; `[RECALL]` the lane's
memory, unchecked; `[INFERRED]` the lane's reasoning. Model memory ends in mid-2026, so each lane
searched for the December 2026 state of every live system.

Weight each file by its own "what I did not read" section. In general: 2026 events, proposal
texts and incident reports were read from primary pages; most papers were read at abstract,
introduction and theorem-statement level; no proofs were read; descriptions of how older systems
work are often `[RECALL]`. File 11 is the thinnest of the lane files, file 12 thinner still.

The landscape lane re-checked about thirty load-bearing 2026 claims from the lane files against
primary pages by search, and all held: Sui ML-DSA-65 on mainnet (9 Dec 2026); Algorand native
Falcon-1024 accounts (Aug 2026); BIP 363 pull request (opened 10 Dec 2026); SEC release 33-11412
(17 Mar 2026); the CLARITY cloture vote (49-50, 15 Sep 2026); Duniter v2 launch (7 Mar 2026);
Linera ceasing operations (Sep 2026); FOCIL declined for Hegotá (10 Dec 2026); Glamsterdam's
tentative 26 Jan 2027 date; the Radix halt (31 Aug to 11 Sep 2026); TON's cap at four shards
(13 Jul 2026); the Ethereum Foundation's BN254 warning (6 Dec 2026); the THORChain (15 May 2026)
and Chainflip (21 Nov 2026) vault losses; the Orchard counterfeiting bug (found 29 May 2026);
Iron Fish; the Cosmos Hub halt and 1,227,121 ATOM move (22-23 Sep 2026); Shoup's Raptor-code
result (ePrint 2026/2338); and Theorem 13 of ePrint 2026/479, read in the paper. A check of this
kind confirms that the event happened and the number is the source's number; it does not confirm
a lane's interpretation.

---

## 0. Findings that cut across pieces

Each is stated with the file that sources it. The reasoning that joins them is `[INFERRED]` by
the landscape lane.

1. **The current pqois toolset is provably quadratic, and at its likely validator count that is
   the right answer.** Ducros, Loss and Rambaud (ePrint 2026/479, Theorem 13): with a public
   random string, pairwise authenticated channels and signatures that cannot be compressed,
   partially synchronous Byzantine agreement needs on the order of n·t transmissions even in runs
   with no faults (02 §2; theorem text checked). That is exactly "authenticated channels plus
   hash-based signatures". The known escapes are a VRF for private self-selection, succinct
   proofs over sets of signatures, a static adversary, private channels with erasures, or
   agreement that leaves out a small fraction of honest parties (02 §2 table). Separately, every
   stake-free validator set surveyed has fewer than 100 active validators (Canton 13 nodes,
   Stellar 7 organisations, XRPL about 35, Tempo and Arc about a dozen; 01 §12), and for n
   between 100 and 1,000 nothing in the literature beats flat all-to-all voting; the lane's
   arithmetic puts the crossover with post-quantum sortition near n ≈ 8,000 (02 §11). So the
   subquadratic question is real only if the membership rule can produce thousands of
   validators, and membership (piece 1), not consensus, is the binding variable.
2. **Release shares cap what any scalable consensus could save.** If the release threshold is
   over all validators, each node handles Θ(n) shares per slot whatever the agreement protocol
   costs (02 §12, V7). A committee holding the release key removes that, and changes the L12/L19
   analysis.
3. **Three lanes independently found 2026 failures of committee-held threshold keys.** A rotating
   open set holding threshold-ECDSA vaults was emptied twice: THORChain by one hostile member who
   leaked key shares through 864 failed signing rounds, Chainflip through a memory-safety bug in
   the validators' messaging library (05 §5). Sui's third halt in two days came from a per-epoch
   DKG failing during restarts (09 §3). A threshold-FHE committee can read everything and leaves
   no evidence (07 §4). "Chain-owned threshold keys" and release shares need: key material that
   survives restarts, an abort path that leaks nothing, and a membership change that does not
   need a fresh interactive ceremony on the critical path.
4. **December 2026 reset every post-quantum schedule, and the trigger was classical.** After the
   early-December announcements about AI-found weaknesses in classical cryptography (L16 §0.2)
   and the Ethereum Foundation's 6 December warning that BN254 "should now be treated as
   insecure, including against classical, non-quantum attackers", Ethereum moved its target from
   December 2028 to the first half of 2027, Solana to February 2027 for ML-DSA-44 transaction
   signing, and Sui shipped ML-DSA-65 user signatures on 9 December (08 §0, §3, §4, §6). These
   are mostly plans. Everything that wraps a hash-based proof in a BN254 pairing proof for cheap
   verification on Ethereum (most "zk" bridges, EigenDA, 0G) is now under a classical warning as
   well as a quantum one (05 §2, 04 §5).
5. **The field is split on lattices versus hashes, and a new chain should not have to choose
   once.** Solana, Sui, Hedera, NEAR and XRPL enshrine or plan ML-DSA; Algorand uses Falcon;
   Ethereum's protocol track, Aptos and Bitcoin's drafts avoid lattices and use hash-based
   schemes (08 §0, §8). A November 2026 paper gives quasi-polynomial quantum algorithms for
   module lattices over power-of-two cyclotomics, which its authors call "not practical for the
   parameter sets of ML-KEM and ML-DSA" (08 §9, abstract and scope bullets only). The design
   lesson every migrating chain reports is the same: scheme identifier in the address, key
   carried with the signature, a specified seed-to-key derivation, a pre-committed backup key
   under a second assumption, and bytes priced from the first day (08 §11, §12).
6. **Sealing changes which fee and ordering mechanisms mean anything.** A base fee on resources
   declared in a clear envelope, a fixed fee with rate-limited admission, and batch clearing
   survive sealing and need no staked token. Forced inclusion and several independent includers
   matter more, because exclusion by envelope is the censorship lever that remains.
   Proposer-builder separation, order-flow auctions and position auctions lose their content
   (06 §0.1). The larger measured MEV (arbitrage against outside prices, probing spam) reads
   public state and is untouched by sealing (06 §6).
7. **Declared inputs give parallel execution and leak under sealing.** The execution model
   nearest to "parallel, hash-provable, bounded" is cells or objects with declared inputs under a
   binary hash Merkle tree with a per-byte deposit (03 §11). A declared input list in the clear
   tells an observer which cells a sealed transaction touches; inside the seal it still gives
   parallelism, because execution follows opening (03, lane inference). Per-object fee markets
   have the same dependence (06 §0.1).
8. **"No staked token" is one decision that fixes or constrains five others.** Who is paid and in
   what (06 V4; 01 V5), what a storage deposit is denominated in (03 V5), who votes on upgrades
   (09 V1), what a misbehaving validator loses (01 V4), and how a client that was offline for a
   year catches up when nothing can be slashed (05 V3; 01 V6). No surveyed system solves the last
   one without stake.
9. **Hidden amounts hide counterfeiting, and the defence that worked was a public value
   boundary.** Zcash's Orchard circuit had a soundness bug for four years; Iron Fish's note tree
   let an owner spend a note more than once and the chain was abandoned; in neither case can
   exploitation be ruled out from chain data (07 §1, §10). What contained Zcash's was a
   per-pool public balance and a consensus change within days (07; 09 §4).
10. **The cheapest privacy is not replicating the data.** Need-to-know designs (Canton;
    proof-carrying client-side validation such as Compact Shielded CSV, which is hash-only at 96
    bytes on chain per payment with consensus verifying nothing) are the only family in piece 7
    that lowers cost, and the same idea is the "locality" lever in piece 10 (07 §6; 10 Part 1).
11. **What other chains were willing to share, and what they were not.** Members bought data
    availability, software, messaging and a bridge to a large asset base. A leased validator set
    and ordering as a service found no buyers: Cosmos is removing Interchain Security from the
    Hub, and Astria halted (11 §15). In the one cross-protocol measurement found, every production data-availability
    layer ran below 40% of capacity (04 §3). A pqois that sold ordering-with-sealing to other chains would be selling
    the service with the weakest precedent; Canton's synchroniser is the nearest working model
    (11 §17).
12. **No bridge is post-quantum end to end, and "light client, therefore safe" failed in 2026.**
    A catalogue to July 2026 counts 72 incidents and 3.52 billion dollars; signer-quorum
    compromise is 11 incidents and 1.1 billion, code bugs including verifier bugs 43 and 1.9
    billion (05 §5). In 2026 proof-verifying bridges lost money through verifier bugs, and
    correctly verifying bridges paid out on value the source chain had wrongly created. What
    limited losses was caps, rate limits and automatic solvency halts, not the verification
    model (05 §5, V6).
13. **Every governance system has a fast side door.** Upgrades take effect when operators run
    them: 2f+1 to change rules, f+1 to halt. Every on-chain governance system surveyed also has
    a small named group that ships security fixes first and asks afterwards (09 §0, §4).
    Constitutional Consensus covers only (participants, threshold, timeout); code and
    emergencies are outside it (09 §8).
14. **One-time hash keys make signer state part of the safety argument.** A check-then-write race
    in a widely used threshold signer caused a double-sign and a slash in 2025 (12 §E). With
    one-time keys a double-sign also leaks key material. The same durable-erasure discipline is
    what the adaptive-security results (02 V4) and the history-rewrite defences (01 V6, 05 V3)
    assume.

## 0.1 Corrections to earlier pqois notes found on the way

- Linera ceased operations in September 2026 before mainnet (03; 07; 11; checked). The prior-art
  D2 note treats it as a live design; the design stands, the deployment evidence does not exist.
- Solana's Votor (Alpenglow's voting protocol) went live on mainnet on 2026-10-21 with about 650
  validators; Rotor is not deployed and Turbine still carries blocks (02 §13; 04; `[SEARCH]`,
  solana.com pages are behind a bot check). The prior-art notes treat Alpenglow as specified
  only. A 2026 note says Alpenglow's combined 20% Byzantine plus 20% crash claim "has been
  refuted" by the Hydrangea paper (12 §G; the refutation itself was not read).
- "No compact post-quantum quorum certificate exists" remains true for anything deployed or
  constant-size; polylogarithmic ones exist on paper for a static adversary (02 §13).
- Frosty's authors are Buchwald, Buttolph, Lewis-Pye, O'Grady and Sekniqi; Avalanche's Primary
  Network still runs Snowman, and Simplex is an experimental per-L1 engine (02 §13).
- The F note's leanXMSS signature size (2,404 B) has moved to 1,894 and 2,264 B in the December
  drafts; its 40-64 KB certificate at n = 100 is the in-protocol size, 96 KB for an outside
  verifier once keys and Merkle paths are counted (08; 05).
- Penumbra Labs has wound down; whether the chain still runs was not established (07). L16 §5
  describes it as deployed.
- The Cosmos SDK's own documentation says not to enable ML-DSA consensus keys on chains that use
  IBC (05 §6).
- VeChain, BNB and Plasma are stake-based in 2026, not proof of authority (01).
- `~/paperbin/libra-2019.pdf` is the Xie et al. zero-knowledge paper, not the Libra
  white paper (01).

## 0.2 How the variables depend on each other

`[INFERRED]`. Read "A → B" as "deciding A narrows B".

- Membership rule (1) → validator count → consensus regime (2), certificate form (5, 8),
  dissemination topology (4), fee recipient (6), electorate (9).
- Sealing (L16) → fee envelope and admission (6) → what a transaction declares in the clear (3)
  → parallel scheduling and per-object pricing (3, 6).
- Signature family (8) → bytes per transaction → fee dimensions (6), block and packet limits
  (4), account model (3), hardware-wallet support (8).
- One-time or few-time validator keys (F note; 8) → durable signer state (12) → adaptive
  security by erasure (2), history-rewrite defence (1, 5).
- Finality object for outsiders (5) ↔ availability certificate (4) ↔ light-client catch-up (5)
  ↔ roster hand-off certificate (1; prior-art §5.6). These are the same transferable
  post-quantum object asked for four times.
- Native asset or not (1, 6) → storage deposit unit (3), validator pay (1), governance without
  coin votes (9), securities question (1 §11).
- Threshold key held by the validator set (release shares; beacon in 12) → restart and
  reconfiguration procedure (9, 12) → custody of anything foreign (5).
- Where confidentiality lives (7) → what validators can check (3), compliance position of named
  validators (7 V7; 1 §11), wallet sync and the read path (12; L24).

---
## 1. Sybil resistance and membership without token staking

File: [01-sybil-membership.md](01-sybil-membership.md). There are seven bases a validator set can
rest on; sortition, trusted hardware and reputation are layers that need one of the seven
underneath.

| Approach | Systems (2026) | Cost | What it buys | Pain observed | PQ status |
|---|---|---|---|---|---|
| Named set, an authority or foundation admits | Tempo, Arc, XRPL default list, Hedera council | an admissions process; one pen-holder | fast BFT with known n; legal accountability; no token | key-custody concentration; XRPL stop Feb 2025; sets stay small | signatures swap directly; deployed ones use Ed25519, BLS, DKG |
| Named set, incumbents vote | Canton (13 nodes); Constitutional Consensus (paper) | two-thirds vote per change | no single pen-holder; rule on chain | minted-coin rewards raise the securities question | hand-off certificate is the one transferable PQ object |
| Quorum slices | Stellar (7 tier-1 organisations) | slice monitoring | no admitting authority | 2019 halt; converged on a standard list | signatures only |
| Personhood | Idena (43 online), Humanode (70) | recurring ceremony or biometric | equal weight per person | counts follow subsidies; AI and rental | credentials pairing or discrete-log today |
| Work, storage, space | Bitcoin, merge-mining, Chia, Filecoin | continuous resource spend paid by a reward | open entry, objective history | pools; needs a coin; Filecoin drafting a move to stake | hashes: best of all families; VDFs and Filecoin's SNARKs are not |
| Rationed vouching | Duniter v2 (live Mar 2026; vouched "smith" validators) | slow growth; graph checks at admission | no authority, no capital | bound rests on members' diligence | signatures only |
| External-asset bond or continuous fee | Babylon, EigenLayer, Symbiotic; Avalanche L1 fee; Cosmos ICS (being removed) | capital or ongoing payment; a trusted path between ledgers | slashable capital without an own token | ICS failed commercially; slashing veto committees | not PQ anywhere deployed |
| Layers: sortition, trusted hardware, reputation | Algorand, Avalanche sampling; HammerHead | a VRF or beacon; vendor trust; performance evidence | sub-linear messages; better leaders | inherit the base's concentration; forged attestations 2025 | lattice VRF about 10 KB; hash-based coin |

**Open variables for pqois.**

1. *Who holds the pen.* Keep open: one administrator or foundation list; the incumbents'
   supermajority as a constitutional amendment. Each node's own slices conflicts with "n ≥ 3f+1
   known validators". Decided by launch-set size and by whether a dissenting minority must be
   able to continue alone.
2. *What makes an identity scarce.* Keep open: a named organisation with a public record as a
   non-voting node plus diversity criteria (XRPL's); rationed vouching with expiry, distance and
   voucher liability (Duniter's smith web); a reward-free external bond or continuous fee.
   Decided by who the validators are meant to be, a simulation of the Sybil bound on a realistic
   trust graph, and Duniter v2's first year of data.
3. *ember's gate "seed OR N vouches OR bond".* As described it has no ration on vouches, so the
   two-thirds ratification is the real gate (lane inference). Keep open: the disjunction; a
   conjunction for some classes; "nominate by vouch, admit by two-thirds".
4. *What misbehaviour costs.* Removal only; removal plus an external bond; removal plus contract
   liability of a named party. Decided by which offences can be proved to a third party (today
   one: signed equivocation).
5. *How validators are paid.* Nothing (XRPL, Stellar); fees in the transacted asset split
   equally or by performance; validators pay dues. Decided by per-validator running cost with
   post-quantum vote sizes and by whether pqois has a native asset at all.
6. *History-rewrite defence with nothing to slash.* A chain of hand-off certificates plus a
   weak-subjectivity window; forward-secure hash-based vote keys; anchoring configuration digests
   in an external ledger.
7. *Set size and sampling*, *one instance or federating instances*, *legal form of the validator
   group*: see the file. The legal section records that the SEC's March 2026 interpretation
   treats covered protocol staking as outside the securities laws and says nothing about
   permissioned sets; market-structure legislation failed cloture in September 2026.

## 2. Consensus and finality, with the weight on subquadratic protocols

File: [02-consensus-scalable.md](02-consensus-scalable.md). Byzantine agreement far below n²
under post-quantum assumptions exists on paper in three forms, none deployed with post-quantum
cryptography.

| Approach | Systems / papers | Cost | What it buys | Pain / status | PQ status |
|---|---|---|---|---|---|
| All-to-all votes, known validators | Simplex family, Tendermint, Votor (mainnet Oct 2026, about 650 validators) | O(n²) messages | deterministic safety at n ≥ 3f+1; accountable if signed | 129 Mbit/s per node of hash votes at n = 1,500 (simulation) | hashes and MACs suffice; no compact certificate |
| Linear with aggregate signature | HotStuff family, Ethereum committees | O(n) if the certificate is O(1) | 10⁵ to 10⁶ signers | Ethereum 2023 finality delays | depends on BLS; replacement is a hash-SNARK aggregate or capping the signer set |
| Public committee from a beacon | Dfinity, Ethereum, EIP-8558 "Orbit" | n·λ | no VRF | committee is a target | hash-only possible; static or economic security |
| Private sortition by VRF | Algorand, Chen-Micali, Abraham et al. | n·λ, λ ≈ 2,000 to 10,000 | adaptive security, 1/3 − ε | every node still receives λ messages per step | hash-based (about 3 KB) and lattice (about 5 KB) VRFs exist |
| Almost-everywhere trees, no cryptography | King-Saia 2010, Gelles-Komargodski | polylog to Õ(√n) bits per party | no computational assumption; adaptive (King-Saia) | synchronous; never deployed; a 2006 proof gap repaired in 2025 | unconditional, given private channels |
| Trees plus succinct certificates | Boyle-Cohen-Goel; Fernando-Gelles-Komargodski | polylog per party, unmeasured | everywhere agreement, checkable certificate | static adversary; never deployed | LWE batch arguments or recursive hash proofs |
| Sampling / metastable | Snowman on Avalanche (615 validators), Frosty | O(k) per node per round | per-node cost independent of n | 2024 six-hour stall; liveness proved only against O(√n) | channels only; no transferable finality proof |
| Asynchronous, hash-only | Das et al., HashRand, FIN | Õ(n²) to O(n³) | no timing assumption | none at scale | hash-only today |

**Open variables.**

1. *Validator-count regime.* Hundreds, flat; thousands with a per-slot committee; unbounded with
   almost-everywhere trees and succinct certificates. Decided by piece 1 and a per-slot byte
   budget.
2. *Committee selection, if any.* Public from a beacon (hash-only, static security; with no
   stake there is no slashing to make a public committee economically safe); private by a
   post-quantum VRF; no committee, with private recipient sampling.
3. *Adversary model.* Static; adaptive with erasures (one-time hash keys make this cheap if
   forgetting is durable); strongly adaptive with almost-everywhere termination.
4. *One protocol or two.* A single quadratic protocol; a cheap common case with a quadratic
   fallback (Frosty, optimistic Gelles-Komargodski).
5. *Release-share threshold.* Over all validators, or a committee holding the release key
   (finding 2 above).
6. *Finality proof for outsiders at large n* (shared with pieces 5 and 8): full list;
   hash-SNARK aggregate; sampled-committee signatures. "Nothing transferable" conflicts with
   checkable accountability.

## 3. State and execution models

File: [03-state-execution.md](03-state-execution.md). No deployed chain executes an ordered log
in parallel, proves state with hashes only, and bounds growth. Nearest: cells or objects with
declared inputs under a binary hash Merkle tree with a per-byte deposit (CKB and Ergo are
closest); it gives up synchronous calls into shared state.

| Approach | Systems | Cost | What it buys | Pain observed | PQ status |
|---|---|---|---|---|---|
| Undeclared global accounts, sequential or optimistic | Ethereum, Monad, Sei, Aptos | wasted re-execution under contention | synchronous composability | state growth; hot-contract ceilings | neutral; the signature is the cost |
| Access list published by the first executor | Ethereum EIP-7928 (testnets; mainnet tentatively Jan 2027) | about 92 KiB per block | parallel verification, sync without execution, the diff a prover needs | none yet | hash only |
| Client-declared access | Solana, Sui, Fuel, UTXO family | bytes; clients must know their footprint | conflict-free scheduling; per-object admission | Solana lock contention; Sui scheduler halts 2024, 2026 | neutral |
| UTXO, eUTXO, cells | Bitcoin, Cardano, Ergo, CKB | no shared state in a call; batchers | determinism before submission; deletion is normal; single-use keys | Cardano contention; Bitcoin output-set fights | most natural fit for hash-based signatures |
| Notes with client-side proofs | Aleo, Aztec, Miden | client proving; nullifiers never shrink | privacy; chain verifies instead of executing | Aztec 2026 proving-system bug | Miden hash-based; others not |
| Actors, asynchronous messages | Internet Computer, TON, NEAR | no atomicity across calls | sharding without cross-shard commit | TON capped at four shards, Jul 2026 | neutral except threshold-BLS certificates |
| Capacity or deposit for state | CKB; Solana, Aptos, Sui, NEAR | capital locked; price tied to a token | a hard bound (CKB) or a price (others) | Solana's price judged arbitrary by its own developers | neutral |
| Binary hash Merkle state tree | Ethereum EIP-7864 (draft); Verkle abandoned | migration; hash undecided | about 1 kB branches, hash-only | years lost on Verkle | yes |
| Programmable account validation | EIP-8141, Aptos, CKB locks, Miden | interpreted verification; mempool restrictions | scheme agility, rotation, sponsorship | conflicts with partial statelessness | the route every chain takes to PQ |

**Open variables.**

1. *Who supplies dependency information.* The client declares inputs; the first executor
   publishes an access list; both. Under sealing the client's list is either in the clear (leaks)
   or inside the seal (still parallel after opening).
2. *Composability.* Synchronous inside one transaction over declared cells; asynchronous
   messages; none (eUTXO).
3. *Shared mutable state.* Per-cell sequencing with congestion control; invariant-confluent cell
   types; balance accumulators (Sui added these late and halted three times in May 2026).
4. *State commitment.* Binary Merkle with a conventional hash; with an algebraic hash; a cheap
   set hash per block plus a lagged Merkle root.
5. *Growth rule.* Capacity-as-deposit with a hard bound; refundable per-byte deposit; rent with
   freezing. A deposit presupposes a fee asset with a meaningful price.
6. *Account and key model.* Tagged protocol-native verifiers with a stored key; programmable
   validation only; both.
7. *Virtual machine.* A fixed verified effect kernel with no general VM; RISC-V; Move.
8. *Failure containment.* One verified implementation that halts on divergence; two
   implementations; per-transaction fault isolation that also covers scheduling, fee charging
   and decoding.

## 4. Data availability and dissemination

File: [04-data-availability.md](04-data-availability.md). Two problems: getting a block to the
validators, and convincing outsiders it was published. Every per-node cost below the block size
holds only for nodes that do not need the data; nothing lowers the cost for a validator that
executes.

| Approach | Systems | Cost | What it buys | Pain observed | PQ status |
|---|---|---|---|---|---|
| Whole-block gossip; compact blocks | Ethereum, Bitcoin (BIP 152) | n·\|B\| total, or 6 B per known transaction | simplicity | compact blocks need a shared mempool, which sealed or leader-direct transactions lack | signature only |
| Erasure-coded relay, tree or one layer | Solana Turbine; Rotor (not live); RaptorCast | κ·\|B\| leader upload; 1 to 3 hops | removes the leader bottleneck | Solana 2020-2023 outages; Rotor's optimality assumes bandwidth ∝ stake | Merkle path per shred plus one signed commitment |
| Hash-only reliable broadcast / dispersal | Cachin-Tessaro, AVID-M, Simplex-family dispersal | 1.5 to 3·n·\|B\|, or O(\|B\| + κn²) | agreement on the payload with no signatures | few deployments | hash-only |
| Certificate of availability before ordering | Narwhal, Quorum Store | a quorum certificate per batch | parallel dissemination | Sui dropped its certified DAG | 23 KB to 2.2 MB as a list, or a SNARK |
| Sampling plus fraud proofs | Celestia L1 | Θ(√N) header; 16 samples; one honest full node; a delay | availability for light clients under a dishonest majority | 1.7% utilisation; selective disclosure unmitigated | hash-only |
| Sampling plus KZG | Ethereum PeerDAS, Avail, EigenDA | 48 B commitments and proofs | immediate validity | supernode reliance; BN254 warning (EigenDA, 0G) | pairings and trusted setup |
| Sampling plus hash-based validity | FRIDA, ZODA, EIP-8479 (draft) | 150 KB to 1.5 MB commitments, or a per-block STARK | pairing-free validity without fraud proofs | none deployed | hash-only |
| Committee-attested dispersal | Celestia Fibre, Espresso, Walrus, EigenDA | (redundancy/n)·\|B\| per member | throughput | trust in the quorum; short retention | data path hash-only in several; certificates classical |

**Open variables.**

1. *When a validator may vote.* After full reconstruction; after verifying its own shard, with a
   later certify-or-nullify step; after a shard check that itself proves a valid encoding.
   Decided by latency at the intended n and by whether a release share on COMMIT can tolerate a
   body that later fails to decode. The code must be MDS (Shoup, ePrint 2026/2338:
   reconstruct-later designs are insecure with Raptor codes).
2. *Topology.* One sampled relay layer; everyone echoes one fragment; leader to all. Without
   stake weights Rotor's optimality argument does not carry over as stated.
3. *Is availability a transferable object.* No, votes imply possession; a list of hash-based
   signatures; short reveals on a digest consensus already fixed (about 1.6 KB at n = 100).
4. *Sampled availability for outsiders.* None; a fraud-proof square; hash-based validity.
5. *Retention, transaction ingress, transport*: see the file.

## 5. Light clients, bridges and interoperability

File: [05-light-clients-bridges-interop.md](05-light-clients-bridges-interop.md). A phone can
verify pqois at about 100 validators with a plain list of one-time hash signatures on a
checkpoint (64 KB in protocol, about 96 KB for an outsider); that proves a quorum signed, not
that execution was valid. No deployed bridge is post-quantum end to end.

| Approach | Systems | Cost | What it buys | Pain observed | PQ status |
|---|---|---|---|---|---|
| Sampled committee signature | Ethereum sync committee | 512 BLS keys per 27 hours | cheap client | unslashable sample; removal drafted | no |
| Full quorum signatures with a trusting period | Tendermint/IBC, Sui, Aptos | n signatures per update | accountable, simple | client expiry; three critical IBC bugs caught before exploitation | no; ML-DSA keys break IBC today |
| Compact certificate | Algorand state proofs (Falcon) | hundreds of KB every 256 rounds | catch-up without every vote | none found | yes |
| SNARK light client, pairing-wrapped | SP1 Helios, IBC v2, zkBridge | 200-310 k gas; a paid prover | cheap on-chain verification | wrap not PQ; BN254 warning; verifier bugs lost money in 2026 | no |
| Hash-based proof verified directly | none in production | 4-15 M gas on Ethereum (arithmetic, unmeasured) | post-quantum, transparent | unbuilt | yes |
| Optimistic verification | Across settlement, BitVM2 bridges | a challenge window and a watcher | cheap happy path | Nomad 2022; a 200-second window that disputed nothing | depends on the dispute proof |
| External verifier committee | Wormhole, CCIP, LayerZero, Hyperlane | signatures | any chain, fast | the largest losses | no |
| Threshold-key custody, rotating open set | THORChain, Chainflip | interactive signing; bonds | native swaps | both emptied in 2026 | no; foreign chains accept only classical signatures |
| Hashed-timelock swaps; intents with solvers | atomic swaps; ERC-7683, Across, NEAR Intents | locked capital; solver fee | no custodian; user never holds a bridged asset | usability; router incidents | lock is hash-based |

**Open variables.**

1. *Finality object for outsiders.* Plain list of one-time hash signatures; hash-based SNARK
   aggregate (185-230 KiB); lattice aggregate (62-109 KB). Decided by validator count and
   whether the consumer is a phone or a contract.
2. *What the certificate covers.* Ordering plus a separately signed state root; plus a validity
   proof; plus an optimistic claim.
3. *Catch-up without stake.* A trusting period backed by key erasure and a bounded roster term;
   each hand-off timestamped in an external chain; coin-holder checkpoints (token-weighted,
   though nothing is locked). No precedent solves this; it needs analysis.
4. *How another chain verifies pqois.* Direct post-quantum verification; optimistic with a
   hash-only dispute game; no far-side verifier in a first version (swaps and intents only). A
   pairing wrap conflicts with "no pairings".
5. *Custody of foreign assets.* None; a fixed named federation with per-origin caps; a
   BitVM-style 1-of-n for Bitcoin.
6. *Containment.* Per-origin escrow, caps and rate limits no key can lift without a delay; a
   pause-only authority; automatic solvency halts.

## 6. Fees, MEV and ordering markets

File: [06-fees-mev-ordering.md](06-fees-mev-ordering.md). See finding 6 for which mechanisms
survive sealing.

| Approach | Systems | Cost | What it buys | Pain observed | PQ status |
|---|---|---|---|---|---|
| Burned base fee plus tip | Ethereum, Avalanche, NEAR, Monad | one header field | predictable price off-peak | first-price fallback in spikes; the tip carries MEV | n/a |
| Several fee dimensions | Ethereum blobs; EIP-7706 (stagnant), EIP-7999 (draft) | packing becomes a knapsack | independent pricing of data, execution, state | blob fee at the 1-wei floor in 49% of blocks until a reserve price | n/a |
| Fixed or dollar-clamped fee, throttles | Hedera, XRPL; Tempo, Arc (stablecoin fee) | an exchange-rate source or issuer dependence | predictability; no native token needed | rationing by arrival; Tempo's conversion pool ran dry Nov 2026 | n/a |
| Per-account or per-object pricing | Solana scheduler priority; Sui congestion control | declared write sets | hot spots do not raise everyone's fee | Solana ingress spam unpriced; cancelled transactions on Sui | n/a |
| Charge the declared limit, pre-charged | Monad, Tempo | users overpay or wait for a refund | fee solvency under order-then-execute | Monad's proof found three design bugs | n/a |
| Sponsor or application pays | paymasters, Solana fee payer, ICP cycles | sponsor's own admission rule | zero fee for users; a natural clear envelope | sponsor is a quota authority | sponsor's signature is PQ-sized |
| Anonymous rate-limit tokens | RLN (testnet), Privacy Pass (off chain) | an issuer or membership set; a proof per message | admission without identity | not deployed on a ledger at scale | deployed forms not PQ; a PQ token measured 85-175 kB |
| Proposer-builder separation; order-flow auctions | MEV-Boost, EIP-7732; MEV-Share | relays or a committee; a trusted intermediary | unsophisticated proposers; refunds | one builder above 50%; relay loss 2023 | BLS today |
| Inclusion lists; multiple concurrent proposers | EIP-7805 (declined for Hegotá); Cadence, Constellation (papers) | a per-slot committee; duplicates and a merge rule | bounds censorship | not shipped | signatures only |
| Express lane auction | Arbitrum Timeboost | a trusted auctioneer | treasury revenue | three winners in 99.74% of rounds; about 30% reverts | n/a |
| Batch auction; cancel or maker priority | CoW, Penumbra; Hyperliquid | batch latency; type-aware ordering | no intra-batch ordering rent; less stale-quote sniping | solver concentration | n/a beyond the seal |
| Receive-order fairness | Themis, Aequitas, Pompe | 1.5 to 18 times communication; n ≥ 4f+1 for the strongest | no discretionary order | Condorcet attack; latency race; no deployment | signatures, more of them |

**Open variables.**

1. *What is priced.* One base fee on a declared limit charged in full; two or three dimensions
   (bytes, execution, new state) each with a reserve price; a fixed schedule per class.
2. *How the price moves.* A clamped controller; a validator-set epoch price; a fixed price with
   throttles.
3. *Admission of sealed transactions.* A clear fee envelope signed by the payer or a sponsor and
   pre-charged; prepaid vouchers spent by a hash preimage; anonymous rate-limit tokens.
4. *Unit of account and who is paid.* A stable external asset paid to operators; a burned native
   fee with operators paid from a treasury; no payment. Theory to keep in view: a mechanism that
   is truthful for users and proof against producer-plus-one-user collusion gives the producer
   zero revenue (Chung-Shi, Theorem 1.4); with the allocation rule enforced by MPC, a burned
   posted price with random selection is truthful and collusion-proof for one colluding user and
   provably not for two (Shi-Chung-Wu). That is the theory closest to ticketed lanes.
5. *Order within a batch.* As received; a public deterministic rule applied after release;
   opt-in batch clearing.
6. *Inclusion.* Concurrent includers with a merge and duplicate-pricing rule; an inclusion-list
   committee over envelopes; a rotating proposer with exclusion evidence.

## 7. Privacy after finality

File: [07-privacy.md](07-privacy.md).

| Approach | Systems | Cost | What it buys | Pain | PQ status |
|---|---|---|---|---|---|
| Shielded pool, proof on chain | Zcash, Monero, Namada, contract pools | 2-10 kB and seconds of proving; a permanent nullifier set | amounts, parties, asset hidden; global validity | invisible counterfeiting bugs (2018, 2026); boundary leaks; prosecutions | deployed ones forgeable; hash-based replacement is 100s of kB or one folded proof per block |
| Client-proved private programs | Aztec, Aleo, Miden, Midnight, Mina | a client prover (2.5-7 s on Aztec) | private state and arguments | public-state interaction leaks; circuit bugs | Miden hash-based; Aztec targets end of 2027 |
| Trusted hardware | Secret, Oasis, Phala | near native | cheap confidential contracts | every platform broken 2024-2026; consensus seed extracted | physical trust |
| Threshold FHE / MPC | Zama, Fhenix, Arcium, Partisia | a committee; about 20 tps (vendor figure) | shared encrypted state | the committee threshold reads all, silently | encryption lattice-based; proofs and signatures not yet |
| ElGamal amounts on public accounts | Solana, Aptos | range proofs | amounts only | graph public; two proof bugs in 2025 | worst case: every balance opens later |
| Need-to-know, stakeholder-validated | Canton, Holochain | less than a public chain | content private from validators | no global validity or supply audit | classical keys today |
| Need-to-know, proof-carrying | Compact Shielded CSV, Miden private accounts, Zef | 64-96 B on chain per payment; recursive client proofs | payment privacy and validity with almost nothing replicated | undeployed; data loss is fund loss | CSV hash-only by design; no measured prover |

**Open variables.**

1. *Where confidentiality lives.* A base-layer shielded cell kind; need-to-know cells where
   validators order only commitments and nullifiers; nothing at the base layer.
2. *Who verifies proofs.* Every validator per transaction; an aggregator folding a block's
   proofs; nobody on chain, recipients check.
3. *Note delivery* (the unsolved post-quantum piece). ML-KEM in band; off chain or through a
   private-read layer (L24); a hybridised isogeny key exchange.
4. *Value boundary.* A per-pool public balance with a turnstile; a fully shielded supply with
   periodic proofs.
5. *Shared confidential state.* Not offered; a threshold key held by the validator set;
   per-application committees. The last two conflict with third-party-checkable accountability.
6. *Compliance.* Viewing keys only; plus association-set proofs; disclosure written into
   contracts. Needs legal analysis for a chain with named validators before variable 1 is
   settled.

## 8. Post-quantum chains and migrations

File: [08-post-quantum-chains-migrations.md](08-post-quantum-chains-migrations.md).

| Approach | Systems | Cost | What it buys | Pain observed | PQ status |
|---|---|---|---|---|---|
| Enshrine one lattice scheme, key carried with each signature | Solana SIMD-0759 (ML-DSA-44), Sui (ML-DSA-65, live), Hedera, XRPL draft | 3.7-5.3 KB per signer; limits raised | stateless verification; ordinary signer semantics | Solana switched from Falcon in eight months; bytes unpriced | Module-LWE/SIS; standardised |
| Enshrine Falcon | Algorand (live, -1024) | 1.5-3 KB per signer | smallest lattice bytes | standard not final; floating point | NTRU-SIS |
| Account-chosen verification; hash-based protocol track | Ethereum (EIP-8141, leanSPHINCS) | about 7 KB per signature until aggregated | no lattice assumption in the protocol | depends on an unfinished proof system | hash only |
| Hash-based, stateful fast path with stateless fallback | Bitcoin BIP 363 (draft) | 0.5-4.6 KB stateful, 5.8 KB fallback | hash-only at Falcon-like size when state is kept | state handling pushed to wallets | hash only |
| User-facing stateful one-time signatures | QRL 1.x, IOTA (abandoned), Mochimo | 2-2.5 KB; per-address state | hash-only, simple | reuse is key loss; two of three moved away | hash only |
| Finality overlay with lattice votes | Solana SIMD-0772 (draft) | one 2,420 B vote per validator per finalised block | safety under broken curves, soon | no liveness; bootstrapped by Ed25519 | ML-DSA-44 |
| Hash-based consensus signatures, capped signer set | Ethereum "PQ Orbit" (EIP-8558) | at most 8,192 attesters | no proof system | less stake behind finality; light clients undefined | hash only |
| Hash-based signatures aggregated by a hash-based SNARK | Ethereum "PQ Gasper" (EIP-8530) | provers; 185-230 KiB proofs | all validators keep attesting | waits on verification and audits to July 2027 | hash only |
| Backup roots; proof of seed; freeze with rescue | Solana key registry; Anchorage turnstile; BIP 361 | 114 B per wallet; 2-10 MB proofs; a flag day | recovery after a break | useless for exposed or seedless keys; "confiscation" dispute | hash-based |

**Open variables.**

1. *User signature scheme.* ML-DSA enshrined; hash-based only (semi-stateful or small-parameter
   stateless); two families selectable per address from genesis. Decided by a qualified reading
   of the November 2026 lattice result, the byte budget and fee model, and hardware-wallet
   timings.
2. *Scheme agility.* Scheme id in the address with the key carried per signature; address as a
   handle with a rotatable policy in state; both. Under an encrypted mempool validators cannot
   check an inner signature before ordering, which ties this to piece 6.
3. *Backup and deprecation.* Every address commits at creation to a second key under a different
   assumption; always-hybrid signatures; one scheme plus governance and a seed-proof rescue.
4. *Seed-to-key derivation.* Fix it normatively at genesis for every scheme, or leave it to
   wallets (every chain that left it open regrets it).
5. *Hash output length and family; post-quantum transport from genesis; a deprecation policy
   written at genesis*: see the file.

## 9. Governance and upgrades

File: [09-governance-upgrades.md](09-governance-upgrades.md). Without a token the default is "the
validators decide"; the question is what binds them. Four things have in practice: users' own
validating nodes, a constitution with a bounded veto body, a second chamber, and exit by fork.

| Approach | Systems | Who votes; works without stake? | Cost | Pain observed |
|---|---|---|---|---|
| Off-chain rough consensus | Bitcoin; Ethereum (multi-client); Zcash, Monero (few organisations) | node operators and developers; yes | years (Bitcoin) or 7-12 months (Ethereum) per change | Bitcoin's 2026 minority-chain split; client bugs; Zcash staff exit |
| On-chain token vote | Tezos, Polkadot, Cosmos chains, Internet Computer | token holders; no | weeks; low turnout | bought majorities; confiscations; Tezos bypassed its own vote for 17 security fixes |
| Token vote plus constitution and veto body | Cardano | the committee part works without stake | three bodies | emergency handled outside it |
| Validator vote or feature gate | Solana, Sui, Aptos, Avalanche | validators; yes, one validator one vote | an activation key held by developers | upgrade-caused halts |
| Validator emergency intervention | Sui, Cosmos Hub, Cronos, Hyperliquid | f+1 to halt, 2f+1 to patch; yes | neutrality and finality | Cronos reversed 10,961 blocks; Cosmos Hub moved 1.23M ATOM with no vote |
| Security council | rollups | a named multisig; yes | a standing key | used in 2026 to impersonate an account |
| Immutable base plus versioned opt-in rules | Bitcoin script versions, Zcash pools, Move packages | each object's holder; yes | old rules live forever | slow migration, stragglers |
| Second chamber, sortition assembly, constitutional amendment rule | Optimism Citizens' House; Shapiro-Talmon; Constitutional Consensus | admitted members or current participants; yes | an admission rule; a beacon | early or undeployed; no emergency rule |

**Open variables.**

1. *Who authorises a rule change.* Validators alone, one each, on a named build; validators plus
   a body with a bounded veto; validators plus clients that pin the rule version.
2. *What is amendable on chain.* Only (participants, threshold, timeout); the same extended to
   protocol version and cryptographic suite; full self-amendment.
3. *Emergency authority.* Nothing written; a two-level rule (a fast threshold may halt or
   freeze, only the slow process may move state); design the power out.
4. *Replacing a broken scheme.* Versioned objects with the old scheme sealed behind an
   accounting bound; a flag-day swap with the replacement already dormant in the software.
5. *Implementations.* One extraction from a formal specification; two extractions; two
   independent clients.

## 10. Scale-free mechanisms and the cost accounting

File: [10-scale-free.md](10-scale-free.md). The file answers ember's
scale question in two parts: an accounting of where a chain's cost comes from, and what each
mechanism from networking, physics and biology actually guarantees against Byzantine nodes.

**What is logically necessary** (10 §1.2; the summary is the lane's inference from the cited
results): one execution or one proof per transaction; a constant-factor redundancy of data, with
each node holding about 3/n of it; one quorum, or one probabilistic sample, per object that can
be double-spent; agreement only on what is global by nature (membership, parameters, objects with
several distrusting writers). **What is an artefact of everyone doing everything:** the factor n
on execution, storage and bytes; a total order over operations that commute; everyone checking
every signature. Each artefact has a known remedy; no deployed chain combines them with
post-quantum primitives.

| Mechanism | Per-node cost in n | Faults tolerated | Global property | Deployed | PQ needs |
|---|---|---|---|---|---|
| Plain replicated chain | everything; n votes per block | f < n/3, adaptive | everywhere agreement on a total order | every chain | per protocol |
| Epidemic gossip (Demers, SWIM, HyParView, Plumtree) | fanout O(log n) or constant | crashes, loss, churn; not Byzantine | probabilistic delivery | many datastores | none |
| GossipSub scoring | degree 8 plus digests | Sybil floods in emulation; a 2026 liveness attack with a constant number of well-placed nodes | probabilistic delivery | Ethereum, Filecoin | hashes |
| Byzantine peer sampling (Brahms, BASALT, SecureCyclon) | view ∛n or about 100-200 | roughly 20-40% of identities, if identities are scarce | near-uniform sample | research; one prototype | hashes, or a signature per descriptor |
| Sparse-graph almost-everywhere agreement (Upfal; Chandran-Garay-Ostrovsky) | polylog degree | t = αn Byzantine | agreement for all but O(t / log n) honest nodes | none | none |
| Sampling dynamics (approximate majority, median rule, 3-majority) | O(1) state, 2-3 samples per round | about √n adversarial nodes | almost-stable agreement | research | none |
| Snow family | k samples per round | safety for a constant fraction; fast liveness only for O(√n) | probabilistic agreement, no certificate | Avalanche | channels |
| Ant, bee and neural algorithms | O(1) state | noise and crashes; never an adversary | agreement among non-adversarial agents | nature | n/a |
| Agent-centric ledgers (Holochain, Scuttlebutt, TrustChain) | own log plus neighbours' | fork detection after the fact | eventual consistency; no double-spend prevention | small | a signature per entry |
| Byzantine CRDTs | only the updates one replicates | any number of Byzantine nodes | convergence for invariant-confluent operations only | local-first software | signatures, hashes |
| Sample-based reliable broadcast (Contagion) | O(log n) messages per broadcast | a constant fraction, static adversary, error ε | reliable broadcast, enough for single-owner transfers | research | a signature per broadcast |
| Recursive proofs; fraud proofs and sampling; sampled execution audit | verify one proof, or O(1) samples, or a fraction of blocks | validity needs no honest majority (proofs) or one honest checker (samples) | validity, availability with high probability | Mina; rollups, Celestia, PeerDAS; Polkadot | hash-based recursion is hundreds of KiB; audits need a VRF and a penalty |

On "the human brain pulls it off somehow": the proved ant, bee and neural results tolerate noise,
crashes and delay, not an adversary; the fly connectome has mean degree 20.5 over 127,978
neurons, diameter 13, and fragments when hubs are removed; a brain is not a replicated state
machine (10 §2.6; the summary is the lane's reasoning). What carries over is the cost shape
(sparse, local, hierarchical); what must be added is authentication, verifiability and evidence.

**Open variables.**

1. *Dissemination among validators.* A full authenticated mesh; a sparse overlay with an
   eager-push tree plus digests (no scoring needed when identities are known); erasure-coded
   relay trees (piece 4). Decided by a quorum-coverage analysis under adaptive corruption at
   pqois's n; the nearest data point is fanout ≥ 15 for up to 5,000 nodes (arXiv 2610.21526).
2. *Peer sampling outside the validator list.* Nothing; a Brahms- or SecureCyclon-style sampler;
   address-diversity sampling. Decided by whether anything outside the validator set carries a
   protocol duty.
3. *Non-conflicting path.* None (where Sui ended up); a quorum-certified fast path; sample-based
   reliable broadcast at O(log n) per node (static adversary, probabilistic).
4. *Validity checking.* Everyone re-executes; a sampled audit with escalation (needs a penalty,
   which conflicts with "no staking" unless something else is at risk); a hash-based proof per
   block or per object history.
5. *Research questions the file states with their closest results* (10 §3.3): polylog per-node
   agreement from hashes alone (the gap is between King-Saia's √n and polylog without a VRF);
   whether authentication and equivocation evidence lift sampling dynamics above √n for
   liveness; overlay degree for quorum coverage as a theorem; proof-carrying data from
   hash-based proofs per object history; the smallest set of things that needs the total order
   (no source states a minimality theorem for a full chain); sample-based broadcast against an
   adaptive adversary.

## 11. Layer-0 and interchain architectures

File: [11-l0-shared-security-rollups.md](11-l0-shared-security-rollups.md) (thinner than the
others; most "how it works" text is from memory, the 2026 state and failures are sourced).

| Approach | Systems | Shared | Cost to a member | Pain observed | PQ status |
|---|---|---|---|---|---|
| Relay chain with re-execution | Polkadot; JAM (testnet, target late 2027) | validity, DA, finality, messaging | coretime | unsold cores | classical today; Dec 2026 proposal for hash-based validator master keys |
| Sovereign app-chains plus messaging | Cosmos, Avalanche L1s | a messaging standard | own validators and token | fragmented liquidity | Ed25519; BLS aggregates |
| Leased validator set | Interchain Security (being removed) | validators, slashing | revenue share | no demand | as lender |
| Rollups | Arbitrum, OP Stack, Starknet | DA, settlement, bridge | blob fees, proofs | sequencer outages; council overrides; Base left its revenue share; Polygon zkEVM switched off | KZG, pairing verifiers, BLS |
| Shared sequencer | Astria (halted), Espresso | ordering | ordering revenue | no buyers | BLS |
| DA layer with sovereign rollups | Celestia, Avail | blob ordering and availability | per-byte fee | thin revenue | Celestia hash-based |
| Restaked or borrowed collateral | EigenLayer, Symbiotic, Babylon | slashable collateral | payments to restakers | weak demand | classical |
| Synchroniser for private ledgers | Canton | ordering of encrypted messages | fees | not researched | classical |
| Standalone named-validator L1 | Tempo, Arc, Plasma, Hyperliquid | nothing | recruiting validators; bridges | validator-set interventions | free to choose |

**Open variables.**

1. *Position.* A standalone L1 (the only position with no inherited pairing dependency); a base
   layer selling ordering-with-sealing or data availability; a member of someone else's
   security (conflicts with "no pairings" until the lender migrates).
2. *Internal structure.* One log; fixed subnets; single-owner chains with consensus only for
   shared objects; rotating subsets with on-chain accumulation (JAM). The last two are the ones
   whose per-chain cost does not grow with the number of chains.
3. *Assets with no staked token.* Bridged under a bounded-withdrawal rule; issuer-native
   stablecoins; an unstaked fee asset.

## 12. Pieces the list left out

File: [12-other-pieces.md](12-other-pieces.md) (written by the landscape lane from a handful of
searches; thinnest file).

| Piece | Options | PQ status | Open variable |
|---|---|---|---|
| Randomness beacon | threshold-BLS (drand, Sui, Aptos); per-validator VRF; commit-reveal; hash-based secret-sharing beacons (HashRand, Rubato, Silk) | only hash-based and lattice lines; Silk costs O(κn³) bits per output, 5.4 outputs/s at n = 121 | released round keys; a hash-based beacon beside consensus; no protocol randomness at all |
| Time | proposer timestamp within validator-checked bounds (Solana after Alpenglow); median of validator clocks; none | hash-only or none | whether the ledger exposes wall-clock time and who may set it |
| Oracles | third-party networks; validators as oracle; first-party signed data; TLS attestation | classical signatures everywhere | whether any external data path is enshrined |
| Transport | classical Noise/TLS; hybrid ML-KEM key exchange (libp2p draft still open Dec 2026) | secrecy hybridised, authentication still classical | the post-quantum authenticated channel that signature-free consensus assumes |
| Validator operations | hardware floor (Solana 256 GB RAM and 2-10 Gbit/s; Monad 32 GB and 300 Mbit/s); signer state | n/a | hardware floor; a separate signer with a durable counter |
| Client edge | hosted RPC (Infura 47.5% and Alchemy 31.1% of sampled applications); light clients; private retrieval | n/a | whether the read path is part of the protocol |
| Mechanised verification | model checking; deductive proof of a model; proof about running code | n/a | how far the proof reaches toward the running replica |

Not covered anywhere in this survey: developer tooling and languages beyond what file 03 says;
naming and identity; wallet key recovery beyond file 08; large-file storage; compliance tooling;
whether to issue a token at all and its economics.

---

## What this index did not do

- It does not pick a design. Every "keep open" list is a short list, not a choice.
- The cross-piece findings in section 0 join facts from different lane files; the facts are
  sourced there, the joins are the landscape lane's reasoning.
- The landscape lane did not re-read the lane files in full. It read each file's options table,
  each lane's closing report, and the passages it spot-checked. A claim that appears here and
  matters to a decision should be traced to its tag in the piece file.
- Lane findings that depend on a single secondary source are marked in the piece files and not
  repeated here (for example the Radix history, most Solana fee figures, validator counts taken
  from operator blogs).
- Legal material in file 01 section 11 locates documents; it is not advice.

## Files

- This directory: `index.md`, `01-` to `12-*.md`. Nothing is committed.
- Common brief and per-lane scratch (search output, downloaded specs and papers, helper
  scripts): `<scratch>` (`A/` to `J/`,
  `root/`).
- About 56 PDFs were added to `~/paperbin/` with their `.txt` files; each piece file
  lists its own under "Files" (02 lists 15, 10 lists 31, 01 lists 6, and 04, 05, 07, 08 one
  each).
- One line was appended to
  `<scratch>`
  (ePrint 2026/3410, lattice-based data-availability sampling, newer than the mirror).
