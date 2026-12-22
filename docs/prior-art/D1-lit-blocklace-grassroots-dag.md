# D1: the blocklace / grassroots line and uncertified-DAG BFT, read for pqois

Lane D1 of the L23 survey, 2026-12-21. Literature lane: every claim below is tagged
`[READ]` (paper section / theorem, read in a text file under the directory below), `[RAN]`, or `[INFERRED]`.
"abstract only" is said where it applies. Text files are under
`<scratch>`
(`dl/` = downloads, `txt/` = text made from the ePrint mirror and from `~/dev/breadstuffs/pdfs/`).

Short names: **BC** = Almeida, Shapiro, blocklace CRDT (2402.08068v4). **CM** = Cordial Miners
(2205.09174v6, DISC 2023). **CC** = Keidar, Lewis-Pye, Shapiro, Talmon, Constitutional Consensus
(2505.19216v5, Feb 2026; v1 was titled "Grassroots Consensus"). **GS** = Shapiro, Grassroots Systems
(2301.04391v4). **AT** = Shapiro, Grassroots Platforms with Atomic Transactions (2502.11299v4).
**MY** = Mysticeti (2310.14821v6, NDSS 2025). **SF** = Starfish (ePrint 2025/567, the mirror's
current revision). **QXS** = Qiu, Xiao, Shao, mechanized Mysticeti (IEEE S&P 2026).
**DG** = Dugong (2611.27473, Nov 2026). **BB** = BlueBottle (2511.15361v3, Dec 2026).

---

## 0. What changes the picture (read this first)

1. **The August notes are out of date on one point that matters.** They say grassroots consensus
   is "future work" (GS §2.1). It has since been published: CC is that work, by the same group,
   blocklace-based, derived from Cordial Miners, with epochs, membership change and a
   grassroots theorem (CC Thm. I.2). None of the six 2026-08-08 notes cites it.
   `[RAN] grep -n -i -E 'constitutional|2505.19216|Morpheus' ~/dev/breadstuffs/docs/reference/*2026-08-08.md`
   returns only the "future work" lines. §2 below says what it changes.
2. **The published liveness proofs of both Cordial Miners and Mysticeti have a gap, and for
   Mysticeti there is an explicit counterexample.** QXS constructs an infinite trace after GST in
   which no leader commits, found the same bug in the Sui implementation, and gives a fix with a
   Rocq proof. SF §4 states that CM Prop. 38 "similarly assumes without proof that all honest
   parties synchronize after GST" and gives pacemaker rules that it says repair both. `[READ]`
3. **There is now a public Lean 4 formalization of the whole uncertified-DAG family**, including a
   "Cordial Miners" configuration: DG §5, about 125,000 lines, repository
   `github.com/gdanezis/lean-dag`; Steelhead adds about 21,000 lines on the same repository. `[READ]`
4. **Measured numbers now exist for Cordial Miners** (asynchronous variant), from the Mahi-Mahi
   authors' implementation: 1.5 s at 10 nodes, 2.6 s at 50 nodes on a five-region WAN. `[READ]`
   The CM paper and the CC paper themselves contain no measurements at all. `[READ]`
5. **For large post-quantum signatures the uncertified DAG is the right family, and the work that
   avoids aggregate signatures is IOTA's, not Mysten's.** One signature per block is all the commit
   rule needs (MY §I; CM Def. 14). The metadata reductions that use BLS (Starfish-L, Mysticeti-L)
   are unavailable without pairings; Bluestreak (ePrint 2026/898) gets constant-size block metadata
   "using only hashing and standard signatures". `[READ]`
6. **BlueBottle is the closest published design to "accountability with an external judge":** a
   synchronous guard layer of full nodes that, on a safety or liveness violation of the core,
   agrees on a provable blame set of at least f_c + 1 core validators within 13∆ and reconfigures
   (BB Thms. 12–14). `[READ]`

---

## 1. What "grassroots" means, what is proved grassroots, what is given up

### 1.1 The definitions

- **Original (GS Def. 9):** a protocol F (a family of transition systems, one per finite agent set
  P ⊂ Π) is grassroots if ∅ ⊂ P ⊂ P′ ⊆ Π implies TS(P) ⊂ TS(P′)/P, strictly. A group embedded in
  a larger group can still behave as if alone, and also has new behaviours. Sufficient condition
  GS Thm. 13: asynchronous + interactive + non-interfering (Defs. 11, 12). `[READ]`
- **Newer (AT Def. 18; CC Def. I.1):** *oblivious* (T(P)↑P′ ⊆ T(P′): what P can do alone it can
  still do inside P′) and *interactive* (from any configuration whose P-projection is a P-only
  configuration there is a computation that leaves "alien traces" in P's state). Grassroots =
  oblivious + interactive. AT §6 says this is stricter in two ways (quantifies over all
  configurations, captures internal nondeterminism) and laxer in one (it drops liveness). `[READ]`
- A third, "simpler" definition and "volitionally grassroots" (two groups connect only by mutual
  consent) appear in Lewis-Pye, Shapiro, 2604.25596v2 (Jul 2026). `[READ, abstract only]`

### 1.2 What is proved grassroots, and what is named as not grassroots

| Protocol | Result | Source |
|---|---|---|
| Grassroots Dissemination GD | grassroots | GS Prop. 18 `[READ]` (proof "somewhat informally", GS App.) |
| Cordial Dissemination CD (blocklace) | grassroots; implements GD | GS Prop. 29, Thm. 30 `[READ statements]` |
| Grassroots Flash (payments in personal coins) | grassroots | Grassroots Flash Thm. 2 `[READ statement]` |
| Social network, cryptocurrencies, federation, as atomic-transaction specifications | grassroots | AT Thm. 25, Cor. 26–28 `[READ]` |
| Constitutional Consensus (multi-epoch) | grassroots | CC Thm. I.2 `[READ]`; the argument is two paragraphs and says it "bypass[es] the formalities" |
| GLP / madGLP (logic-programming implementation language) | grassroots | 2510.15747, 2602.06934 `[READ, abstracts only]` |
| All-to-all dissemination | **not** grassroots | GS Obs. 10 `[READ]` |
| Bitcoin, Ethereum (hardcoded seed nodes, global ports) | **not** | GS §2.1 `[READ]` |
| Permissioned BAB with a predetermined participant set, citing Cordial Miners as ref. [16] | **not** ("interfering") | GS §2.1 `[READ]` |
| Anything with one global replicated or distributed data structure (blockchain, DHT, IPFS) | **not** (not oblivious) | AT §1, §4.1 `[READ]` |
| Federated server systems (Mastodon, BitTorrent) | oblivious but **not** interactive | AT §1, §4.1 `[READ]` |
| Single-epoch CC (fixed P) | the property "cannot even be expressed" | CC App. I, note after Thm. I.2 `[READ]` |

### 1.3 What grassroots platforms give up

- No global state and no order between transactions of disjoint participant sets: "transactions
  carried out by different sets of participants need not be synchronized with each other" (AT §1).
  A transaction's participants are named explicitly; everyone else is stationary (AT Def. 4). `[READ]`
- No global liveness of dissemination: information flows only along the social graph (GS §3; GS
  Obs. 10 is exactly the statement that the all-to-all guarantee is incompatible). `[READ]`
- Trust is local and unequal: in Grassroots Flash the *sovereign* r of the r-currency is the one
  party whose approval finalises r-coin payments; "an incorrect sovereign r m[a]y wreck any havoc it
  pleases in its own currency". `[READ, lines 348–364 of txt/grassroots-flash-lewispye-naor-shapiro-2309.13191.txt]`
- AT has **no fault model and no liveness** ("simplified-away", AT §2.1), and its §5 says the
  two-party offer/accept/commit implementation leaves the accepter "in limbo" if the offerer is
  faulty ("Solutions to this are a subject of future work"), and that k-ary transactions need
  consensus with reconfiguration among "multiple dynamically-changing, partially-overlapping sets
  of agents ... This challenge seems to have not been previously addressed in a principled way". `[READ]`
- CC assumes participants with "mutually-known identities"; Sybil admission is "complementary to
  this work" (CC §4 fn. 2). `[READ]`

### 1.4 Which operations need no consensus, in this line

- CC §1: "Many digital social contracts — including social graphs, social networks, and digital
  currencies — require no consensus at all. Those that do require consensus among the contract's
  participants — notably democratic governance and federation ... may execute the protocol on the
  participants' own devices." `[READ]`
- AT: unary (mint) and binary (befriend, swap) transactions are realised by the two parties; only
  the k-ary community transactions (join/leave a federation) need consensus, and only among the
  members of the communities involved (AT §3.3, §5). `[READ]`
- Flash (Lewis-Pye, Naor, Shapiro, 2305.03567v2): a payment system on the blocklace for a fixed
  agent set with f < n/3, asynchronous, no consensus, no reliable broadcast. A payment block is
  final when a supermajority of agents approve it (observe it and no equivocation of it); Prop. 1
  (safety of low-congestion Flash), Prop. 2 (liveness), Lemma 1 (no supermajority approval for an
  equivocation). O(n) communication per payment in the good case, O(n²) worst. `[READ: abstract,
  §3 statements; proofs not read]`
- The Mysticeti line has the same split under another name: Mysticeti-FPC and Sui Lutris finalise
  owned-object transactions with 2f+1 votes and no ordering (§4.4 below).

`[INFERRED]` **pqois cannot be grassroots and should not say it is.** A layer-1 chain with one
validator set and one ledger is a "global platform" in exactly the sense of AT §1 and GS §2.1.
What transfers from this line to pqois is not the grassroots property but two structural facts:
(a) transactions that touch only state owned by their signers need equivocation exclusion, not
ordering, and the validator-set form of that result is Flash (Shapiro co-author) and Mysticeti-FPC;
(b) consensus can be scoped to the parties a transaction affects. In pqois (a) is still performed by
the whole validator set (a supermajority must approve), so the saving is the ordering wait, not the
quorum.

---

## 2. Constitutional Consensus: membership and parameter change

Is CC the "grassroots consensus" the August notes said was future work? **Yes.** GS §2.1: "Devising
grassroots consensus protocols is a subject of future work"; CC v1 (25 May 2025) is titled
"Grassroots Consensus" `[READ, arXiv listing via search]`; v5 proves Thm. I.2.

### 2.1 What a constitution is and how it is amended

- Amendable component: the triple (P, σ, ∆): participants, supermajority fraction ½ ≤ σ < 1, and
  the presumed post-GST delay bound (CC Def. 2.1). The decision rules and the consensus protocol
  themselves are fixed in this paper (§2; making them amendable is future work, §7). `[READ]`
- σ := (n+f)/2n, i.e. the constitution assumes at most f = (2σ−1)n faulty. "Both protocols ensure
  safety with any f < n and liveness if f < n/3" (§2): safety resilience is tunable by raising σ, at
  the price of liveness. `[READ]`
- Votes are transactions. At a periodic deadline each agent proposes a transaction holding the
  latest signed vote it knows from every participant; the first σ-supermajority of such ordered
  transactions in an epoch fixes the vote set; every agent computes the same amendment from it; at
  most one amendment per epoch (§4; Def. 5.1 validity conditions (1)–(3)). `[READ]`
- Rules: P → P′ by a per-member σ-supermajority of the current P, *plus the consent of every new
  member* ("to prevent deadlock from non-responsive members"); σ by the h-rule (raising to σ′ needs
  a σ′-supermajority, lowering needs the current σ-supermajority); ∆ by "suppress outer-f" median
  (§4). `[READ]`

### 2.2 The epoch transition (CC §5, Alg. 2)

1. *Amendment finalisation*: once an agent's amendment protocol outputs a valid decision d, it puts
   d (instead of payload) in every block it issues until d is final.
2. *End epoch*: on finalising a constitutional block with d, the agent calls τ, creates a
   `(coronate, d)` block, sends it to P ∪ P′ and **ceases participation in the epoch**, except that
   it must still answer belated nacks from agents finishing the old epoch.
3. *Start epoch*: a member of P′ starts the new epoch, with d as the new constitutional genesis
   block, on receiving a σ-supermajority **among the old P** of coronate blocks (and after sending
   its own, if it was in P). `[READ]`

### 2.3 What is proved, and how thin the proof is

- CC Def. 2.3 (correctness, "in any run ... in which all valid constitutional amendments are safe"):
  Consistency, Validity, Epoch Liveness, Constitution Amendment Liveness. A constitution is *safe* if
  P is the set running the protocol, there is a correct σ-supermajority in P, and every
  σ-supermajority has a correct majority (§2). `[READ]`
- Thm. E.1 (single-epoch safety), Thm. E.10 (single-epoch liveness), Thm. H.1 = Lemma H.2 + H.3
  (amendments). **Lemma H.2's proof is two sentences**: validity because agents participate only in
  epochs they are members of; consistency "from the fact that agents participate in epochs
  sequentially, namely, they stop running the protocol in epoch i before starting epoch j". `[READ]`
- `[INFERRED]` What the theorem does not cover, and pqois would need:
  - *After-the-fact corruption of a past population* (long-range): the hypothesis is that every
    constitution in the sequence is safe; nothing bounds what former members' keys can sign later.
    `[RAN] grep -n -i -E 'long-range|forget|key compromise|slash'` on the paper finds only the
    related-work sentence about ComChain's "forgetting protocol" (App. J.3), which CC does not adopt.
  - *State transfer to joiners*: a joiner in P′ \ P cannot itself check Def. 5.1 condition (2)
    ("the first σ-supermajority of signed votes ordered in epoch i"); it relies on the
    σ-supermajority of coronate blocks. The coronate set is in effect the hand-off certificate:
    more than σn signatures over d.
  - *In-flight blocks*: an old epoch simply stops; undelivered payload is kept by the agent
    ("retaining D and payload", Alg. 2) and re-proposed. There is no carry-over of an unfinished wave.
  - No stake, no weights (one person one vote), no rate limit beyond one amendment per epoch.
- Cost: one extra finalised block (3δ in the good case) plus the coronate exchange (1δ), during
  which ordinary transactions are displaced ("frequent amendments may starve normal transactions",
  §2), and an old epoch can be garbage-collected only "upon learning that all agents have coronated
  an ensuing epoch" (App. G). `[READ]`

### 2.4 How the ordering protocol differs from Cordial Miners `[READ, CC §3, App. A]`

- Waves of 3 rounds. A second-round block *endorses* at most one first-round block (the formal
  leader's block after a non-quiescent wave; the unique first-round block it approves after a
  quiescent wave). A third-round block *ratifies* a first-round block if it approves a
  σ-supermajority of endorsing blocks. *Final* = a σ-supermajority of third-round blocks ratify
  (Defs. A.1, A.2). τ (Def. A.8) is CM's: recurse to the most recent block ratified in [b], then
  `xsort` what b approves.
- Two modes after Morpheus: quiescent when idle, a "spontaneous leader" for an isolated
  transaction, round-robin formal leaders under load.
- Round advance is fully specified with timers: nack after ∆, inform the leader after 2∆, give up on
  the leader after 9∆ (Alg. 1; App. D derives the 9∆).
- Dissemination is pull by `nack` blocks and push to the leader by `inform` blocks; these are not
  added to the blocklace. App. A.2 contrasts this with CM's blocklace-based dissemination ("O(n²)
  amortized ... in the good case" for CM against O(n) here).
- A valid block is "well-formed and round depth(b)−1 is advanced in [b]" (Def. A.5). There is no
  `¬equivocator(creator, [b])` admission check, no two-tips rule and no repelling rule. `[INFERRED]`
  So in CC an equivocator's later blocks are still admitted; τ drops the equivocating blocks (Prop.
  E.4); and the only way an equivocator leaves the participant set is a constitutional amendment of
  P, effective at an epoch boundary. That is the paper-level answer to the August finding that
  breadstuffs' `auto_evict_equivocator` mutated the live participant set on gossip arrival.
- App. A.1 assumes "the method of signature allows the public key p to be recovered from a
  signature by p" (as does BC §2.1, "e.g., using ECDSA"). `[READ]` `[INFERRED]` ML-DSA, SLH-DSA and
  XMSS/LMS have no key recovery; a post-quantum blocklace must carry the creator identifier inside
  the signed content, as CM Def. 14 already does (b = (p, a, H) signed by p).
- App. C's O(n²) low-throughput variant, and all of Morpheus (0-QC, 1-QC, 2-QC of size O(κ), §2),
  assume constant-size threshold signatures. `[READ]` `[INFERRED]` Neither is available to a
  hash-based design; CC's high-throughput mode does not need them.

---

## 3. Blocklace-based ordering: model, resilience, latency, complexity, signatures

### 3.1 The blocklace as a datatype (BC)

- A block is (i, C) with C = (v, P): payload and a set of predecessor identities; the identity i is
  hash(C) signed by the creator (Def. 2.1). CLOSED and CHAIN axioms (Defs. 2.3, 2.6). `[READ]`
- Results: the blocklace with the single operation `add` is a pure operation-based CRDT (§3.2) and a
  delta-state CRDT under a generalised delta framework (§3.3); Prop. 5.4 (Eventual Visibility) and
  Prop. 5.5 (Finite Harm: "if p is correct and there is public evidence that q is Byzantine then p
  will eventually stop including q-blocks"), via Lemma A.1 (Byzantine Convergence Time). `[READ]`
- Model: asynchronous; a finite node set Π fixed in §2.1; no bound on the number of Byzantine nodes
  is stated; the hypotheses are the Node Liveness Axiom (Def. 5.1: correct nodes produce blocks
  forever and eventually send every block in their closure to every correct node) and network
  reliability. No consensus, no ordering, no latency claims, no evaluation. `[READ]`

### 3.2 Cordial Miners

- Model (§2): n ≥ 3 miners, f < n/3 Byzantine, adaptive adversary, unforgeable signatures, reliable
  links; either asynchrony or eventual synchrony with known ∆. `[READ]`
- Definitions (App. A): *supermajority* > (n+f)/2 miners (Def. 21); *approves*: b observes b′ and
  no equivocation of b′ (Def. 18); *ratified* by b: [b] contains a supermajority of approvers;
  *super-ratified*: a supermajority of blocks each ratify (Def. 22); *final leader*: leader block of
  round r super-ratified in B(r+w−1) (Def. 24); *cordial block*: acknowledges a supermajority of
  the previous round (Def. 25); τ (Def. 6). `[READ]`
- Theorems: Prop. 3 (a cordial blocklace is leader-safe: every final leader is ratified by every
  subsequent leader); Prop. 9 (τ monotone); Prop. 10 (τ safety); Thm. 8 (sufficient condition);
  **Thm. 13: both protocols are safe and live** (Def. 1: consistent outputs; every correct miner's
  message output by every correct miner with probability 1). Liveness: Prop. 38 (eventual
  synchrony, "if timeout > ∆"), Prop. 43 (asynchrony, via the common-core Lemma 40 and Cor. 41),
  both after an equivocator-free suffix (Prop. 39). `[READ]`
- Latency (Table 1, §7), in blocklace rounds, each one message delay because blocks are sent once:
  eventual synchrony wavelength 3, good case 3, expected 4.5; asynchrony wavelength 5 with a shared
  coin, good case 5, expected 7.5 (leader final with probability ≥ 2/3 per wave). One leader per
  wave, so a non-leader block waits for the next wave. `[READ]`
- Communication (§7): each block has O(n) pointers; amortized per transaction O(n) in the good case
  (f ∈ O(1), synchronous, O(n) transactions batched per block), O(n²) worst case. `[READ]`
- Signatures: one per block, by its creator (Def. 14). There are no certificates and no vote
  messages: approval, ratification and super-ratification are read from pointers. `[READ]`
  `[INFERRED]` A node verifies one signature per received block, n per round, and no aggregation is
  needed for ordering. The asynchronous instance additionally needs one coin share per block in the
  coin round, and CM instantiates the coin with threshold signatures (BLS and others, §6.2 refs.
  [6, 23, 31]); that is the one classical-only primitive in the paper.
- No implementation and no evaluation in the paper. `[READ; also stated by MY §IX and Mahi-Mahi §4]`

### 3.3 Constitutional Consensus

- Eventual synchrony with unknown GST and actual bound δ (§2); safety for any f < n given the
  matching σ, liveness for f < n/3. Leader finalised "within 3δ" after GST in the good case; O(n)
  amortized per transaction under high throughput if each block carries ≥ O(n) transactions (§3.3,
  App. C). One signed block per agent per round; no certificates. No implementation, no numbers:
  "simulating the various scenarios would be productive future work" (§7). `[READ]`

### 3.4 The four claims the brief asked me to check against the papers

| August-note claim | Verdict |
|---|---|
| "CM Alg. 1:5's two-tips rule is the minimum that carries an equivocating pair into a closure" | **The rule is as quoted; the "minimum ... evidence floor" reading is the note's inference, not the paper's.** Alg. 1 line 5 gives one reason only: "two-tips limitation to prevent a Byzantine miner from flooding the blocklace before being excommunicated". The inference is sound (`approves`, Alg. 1:17, needs both blocks in [b]). Note a tension the paper does not resolve: §3 also says "after detecting an equivocation, correct miners ignore the Byzantine miner by not including direct pointers to their blocks". `[READ]` |
| "τ orders the anchor's own closure (Def. 6), finality is consulted once" | **Confirmed.** τ(B) := τ′(b) for the *last final* leader b; τ′ recurses through "the last leader ratified by b in [b]", and the paper says of the recursion "which is not necessarily super-ratified". `[READ, Def. 6 and the sentence after it]` |
| "BC excludes equivocators by a predicate over a block's own causal past (§4.3) and never changes the participant set" | **Confirmed.** polog(B) keeps b iff wf(b) ∧ valid(b) ∧ node(b) ∉ byz(⌊b⌋); byz is defined over a block's closure (and, in §5.2, extended with ¬brep(≺b)); Π is fixed in §2.1 and nothing removes a node from it; repelling is a buffer/acceptance rule (§5.3). `[READ]` |
| "CM's eventual-synchrony round advance (Alg. 4 line 67) needs a leader clause and a timer" | **Confirmed, and it is worse than the note says.** Alg. 4 lines 67–75 have the three leader clauses "∨ timeout", and Prop. 38 is stated "if timeout > ∆". But (i) Alg. 3 lines 52–54 call `es_advance_round()` and then `create_block(completed_round())` without using the returned value, so the pseudocode does not literally gate block creation; (ii) SF §4 and §7: "Cordial Miners' Proposition 38 similarly assumes without proof that all honest parties synchronize after GST". `[READ]` |

Two more corrections to the August notes:
- "Committee growth: neither paper says what happens across a membership change; our join design
  remains ours to justify" (READING-BLOCKLACE, last section): superseded by CC §5.
- MY footnote 10 (the CM preprint "considered a single certificate pattern to be a sufficient
  condition to commit a block. This is not safe"; the published version fixed it): confirmed
  verbatim. `[READ, MY §IX fn. 10]`

---

## 4. Mysticeti and its successors

### 4.1 Mysticeti (MY)

- Model (§II-A): n = 3f+1 per epoch, **static** corruption per epoch, partial synchrony (GST, ∆),
  reliable authenticated links. `[READ]`
- Block validity (§II-C): author signature; round; ≥ 2f+1 distinct hashes of round r−1 blocks; "by
  convention, the first hash must be to the previous block of A". *Support*: the first block for
  slot (A, r) met in a depth-first traversal. *Certificate pattern*: 2f+1 round-(r+1) blocks support
  B; a later block containing that pattern is a certificate. *Skip pattern*: 2f+1 round-(r+1) blocks
  do not support. `[READ]`
- Commit rule (§III-B): direct commit on 2f+1 certificate blocks; direct skip on a skip pattern;
  otherwise indirect via the *anchor*, the first slot of round r′ > r+2 that is to-commit or
  undecided; the output is the slot sequence up to the first undecided slot. `[READ]`
- Several proposer slots per round are allowed; the paper's own evaluation uses two (§VII-A), and
  §III-C says more slots hurt under asynchrony or attack. SF fn. 2: "we have not observed latency
  improvements in both theory and practice in the case of the multileader option". `[READ]`
- Theorems: Thm. 1 total order, Thm. 2 liveness after GST, Thm. 3 agreement, Thm. 4 integrity;
  for the fast path Thm. 5 (epoch-close safety), Thm. 6 (no two conflicting transactions finalised),
  Thm. 7, Thm. 8. `[READ]` **The liveness proof is wrong as published**: Sailfish App. D (ePrint
  2024/472) shows Lemmas 9 and 10 do not hold and reports the authors acknowledged it; QXS §3 gives
  the counterexample. `[READ]`
- Crypto: ed25519 and blake2; "a single signature generation and verification per block" (§I, §VI). `[READ]`
- Measured (§VII): AWS m5d.8xlarge, 13 regions, ping 50–250 ms, 512-byte transactions, 1 s leader
  wait, 2 proposer slots. 10 and 50 validators: sub-second latency from 50k to 400k tx/s, "over
  300k–400k TPS before the latency reaches 1s"; the abstract's headline is 0.5 s WAN commit at over
  200k TPS. With 3 of 10 crashed: about 70k TPS at sub-second latency. Fast path: about 0.25 s at
  low load; 175k TPS (10 nodes) and 80k TPS (50 nodes) under 0.5 s. `[READ]`
- Production (§VIII, numbers "provided by the Sui team"): 137 validators on Vultr in 9 regions,
  5,000 TPS, 250 ms anchor wait: p50 650 ms, p95 975 ms, against Bullshark 2,890 / 4,600 ms.
  Fig. 1: Sui mainnet with 106 validators, p50 1.9 s → 400 ms. "In the past year, no Byzantine
  faults involving equivocation have been observed on the Sui mainnet." `[READ]`

### 4.2 Successors, one paragraph each

**Starfish** (Polyanskii, Müller, Vorobyev; ePrint 2025/567; IOTA). Changes the pacemaker and
separates payload from header. Push pacemaker rules: A2 (create your own block before advancing a
round), C3 (a lagging party creates its block once it holds 2f+1 blocks of that round), B2 (broadcast
history on round advance). Claims "the first rigorous liveness proof for uncertified DAGs" (Lemma 6
synchronisation, Thm. 2 liveness) and latency bounds in the actual delay δ (Thms. 5–11). Payload
goes out as Reed–Solomon fragments with a data-availability certificate formed on the DAG, making
payload communication O(Mn) at the cost of one more round. Table 1 idealised consensus latency:
Mysticeti 4δ, Starfish 5δ, Bullshark 7δ, Sailfish++ 5δ. Measured on EC2 with a synthetic 10-region
latency overlay, 512-byte transactions, 600 ms leader timeout, one leader per round: at 1,000 tx/s
and n ∈ {10, 20, 50, 100} Mysticeti p50 ≈ 470–530 ms, Starfish ≈ 600–700 ms; at n = 100 peak
throughput Starfish ≈ 257k tx/s, Mysticeti ≈ 190k. Leader "chain bomb" at n = 40, f = 13: pull
dissemination drives honest p50 to 32 s (Mysticeti) and 37 s (Starfish); push keeps it at 1.6–2.1 s.
At n = 100 a Mysticeti block's ancestor list is ≈ 2.5–3.8 KB; BLS variants cut the header to ≈ 730 B
but cost ≈ 5.8–8.3 vCPUs per validator against under 1.5. Replaced Mysticeti on IOTA mainnet:
consensus requests −86%, p99 consensus latency −27%, bytes sent per sequenced byte +133%. `[READ:
abstract, §1–§4, §7, §8.1–8.4; appendices only by theorem list]`

**Bluestreak** (same authors; ePrint 2026/898). A non-leader block carries at most two references
(own previous block; optionally the previous leader, which is the vote) plus a *claim* that the
leader two rounds back is certified; only the leader block references everyone. Thm. 1 safety, Thm. 2
liveness under partial synchrony. Per-round metadata communication quadratic; idealised latency
4.5δ, equal to Mysticeti. Measured (one AWS region with emulated ten-region delays, c5d.xlarge, 400 ms
leader timeout, 4,000 tx/s): average block metadata ≈ 320 bytes against Mysticeti's 13 KB at 400
validators, median latency "matches or beats" Mysticeti from 10 to 400 validators; Mysticeti-BLS
could not be run past n = 100 because multi-signature verification saturated the CPU. Also: in a
60-minute capture of one Sui mainnet consensus connection "ancestor references accounted for 91.6%
of decoded block bytes". `[READ: abstract, §1, §5 theorem statements, evaluation setup]`

**Mahi-Mahi** (Jovanovic et al.; 2410.08670; ICDCS 2025). Asynchronous uncertified DAG with several
leaders per round, wave length 5 or 4, leader chosen by a global perfect coin whose shares ride in
blocks (threshold signature). Safety and liveness proofs in its App. C `[not read]`. Measured on AWS
m5d.8xlarge in 5 regions, 512-byte transactions: 50 nodes, 350,000 tx/s at under 2 s (wave 5) or
1.5 s (wave 4); 100,000 tx/s under 1 s. **It contains the first implementation of Cordial Miners**
(asynchronous): 10 nodes ≈ 100–130k tx/s peak, 1.5 s; 50 nodes > 350k tx/s, 2.6 s; with 3 of 10
crashed ≈ 35–40k tx/s, 1.7 s (Tusk: 3.5 s, 3.5 s and ≈ 7 s). `[READ §1, §4, §5]`

**Shoal++** (Arun et al.; 2405.20488; NSDI 2025; Aptos). Certified DAG: fast direct commit on 2f+1
uncertified proposals linking an anchor, every node an anchor candidate, three staggered DAGs.
Average 4.5 message delays against 10.5 for Bullshark. Thm. 1 by reduction to Bullshark/Shoal.
Measured on Google Cloud, 100 replicas in 10 regions (RTT 25–317 ms): 775 ms at low load, sub-second
up to 100k tps, ≈ 140k tps peak. **Message-drop experiment (§8.3): dropping 1% of egress traffic on
5 of 100 nodes at 18k tps raises Mysticeti's latency by 10× (from 700 ms) while Shoal++ rises at most
1.3×.** `[READ: abstract, §8]`

**Sailfish** (Shrestha et al.; ePrint 2024/472). Certified DAG with a leader in every round; leader
vertex commits in one RBC plus 1δ. Evaluation on Google Cloud, 5 regions, 10/20/50 nodes; Table 3 at
n = 10 under failures: 754 ms for Sailfish leader vertices against 1,175 (Shoal) and 1,169 (Bullshark); the
other columns did not extract cleanly. Its App. D is the first published
objection to Mysticeti's liveness proof. `[READ: abstract, Table 1, §6 setup, App. D]`

**BBCA-Chain** (Malkhi, Stathakopoulou, Yin; 2310.06335v2). Certifies only the leader ("backbone")
block with a consistent broadcast that has a probe interface; other blocks go by best-effort
broadcast. Table 1: leader block 1 BBCA (3 trips), non-leader block 1 BEB + 1 BBCA, against 2 and 4
BCB for Bullshark. Theory only in this version: no measurements. `[READ: abstract, §1]`

**HammerHead** (Tsimos et al.; 2309.12713). Leader reputation for Bullshark computed from the
committed DAG and switched at commit boundaries. With 100 validators and 33 faults: 2× lower latency
and up to 40% more throughput. Mysticeti adopts it (MY §III-C, §VIII). `[READ: abstract, results
sentences]`

**Autobahn** (Giridharan et al.; 2401.10369; SOSP 2024) and **Morpheus** (Lewis-Pye, Shapiro;
2502.08465v2). Per-validator data lanes with f+1 proofs of availability plus PBFT-style consensus on
lane tips. Autobahn: 4 message delays on the fast path, 6 otherwise; n = 4 intra-US on Google Cloud:
≈ 234k tx/s at 280 ms against Bullshark's 592 ms; "seamless" recovery after a blip. Morpheus adds a
quiescent leaderless mode that finalises an isolated block in 3δ; Thm. 6.2 consistency, Thm. 6.3
liveness, adaptive adversary, f < n/3; theory only. Both are **certified** designs that assume
constant-size threshold signatures. `[READ: Autobahn abstract and §6 setup; Morpheus §1–§4, §6
statements, §7]`

**BlueBottle** (Vander Vos, Sonnino, Tsimos, Jovanovic, Kokoris-Kogias; 2511.15361v3). Core: an
uncertified DAG at n_c = 5f_c + 1 that commits in 2δ (direct commit on 4f_c+1 votes), plus a 4δ
checkpoint path safe against up to 3f_c equivocating validators. Guard layer: n = 2f+1 by stake,
**synchronous** with known ∆, all validators and full nodes. Thm. 12 accountable safety, Thm. 13
accountable liveness (f_c + 1 identified deterministically, the ceiling of Lewis-Pye et al.), Thm. 14
recovery correctness; recovery within 13∆, at most four recoveries. Measured, about 50 validators
on a WAN, fault-free: 257 ms against Mysticeti's 339 ms at 10,000 tx/s; 268 against 354 at 50,000;
296 against 377 at 100,000. `[READ: abstract, §1–§2, theorem statements, evaluation headline]`

**Dugong** (Danezis, Kokoris-Kogias, Sonnino; 2611.27473; Nov 2026). One parameterised *Decider*
(wave length, vote-is-certificate, commit / skip / cert / link thresholds, parent quorum, schedule,
election mode) that reproduces eight published protocols (Table 1: Cordial Miners and its
asynchronous variant, Mysticeti, Mahi-Mahi, BlueBottle and its asynchronous variant, Orcaella,
Nemo-Nemo) and yields four new ones. Thm. 1 (every configuration implements atomic broadcast in its
model), Thm. 2 (composition with leader scheduling, two-tier checkpoints, responsive liveness, crash
recovery). Lean 4, about 125,000 lines. Reports an omitted tie-breaking rule in BlueBottle's indirect
commit and safety violations in Black Marlin and S-Minnow (App. C). Evaluation is a **simulator**
with cryptography stubbed, n = 46, link latency uniform 40–80 ms, round ≈ 65 ms: two-round protocols
p50 ≈ 255 ms; three-round (Mysticeti) about one round later; "the unpipelined Cordial Miners
variants" one round above Mysticeti (partial synchrony) and two above Mahi-Mahi (asynchrony); the
coin "introduces no measurable overhead". `[READ: §1–§3.3, §4 mechanisms, §5, §6, §7.1–7.2, App. C]`

**Steelhead** (de Angeli et al.; 2609.30163v2). Runs a partially synchronous and an asynchronous
commit rule over one DAG: every k-th round is a coin round; validators pick k by replaying the
committed DAG, with no extra messages. Instantiated with Mysticeti + Mahi-Mahi and with the two
BlueBottle variants. Lean 4, about 21,000 lines; simulation only. "The coin can be instantiated with
threshold signatures, one share per block of the rounds that need a coin." `[READ: abstract, §1–§2,
App. C opening]`

**Beluga** (Zhang et al.; 2511.15517v2; adopted by Sui). Names the "pull induction attack" on the
push-then-pull block synchronisation every production DAG uses (latency up to 50×, throughput down
15× in the attacked baseline) and a synchroniser that bounds it (3× throughput, 25× latency better
under attack). `[READ: abstract, §1]`

**FinWhale** (Ladelsky, Friedman; 2606.26292; DISC 2026): a 2-message-delay fast path on Mysticeti
at n = 3f + 2p − 1; theorems 14–26; no evaluation found. **Odontoceti** (2510.01216, MSc report):
two-round commit at n = 5f+1, ≈ 300 ms at 10,000 tx/s. **Sharpedo** (2609.05580, MSc report):
predecessor of Steelhead. `[READ, abstracts only]`

### 4.3 Reconfiguration in the Mysticeti line

- MY §IV-D: "A deterministic consensus commit C sets the boundary between epochs e and e+1"; the
  fast path needs an *epoch-change bit*, and the epoch closes "upon committing blocks from 2f+1
  validators with the epoch-change bit set" (Thm. 5). MY §VIII: Sui "maintains a fixed committee
  consensus during each epoch, which does not require Mysticeti-C to support unscheduled
  reconfiguration", and "Byzantine behavior in Sui is handled through shifts in stake delegation
  between epochs". `[READ]`
- Sui Lutris (2310.18042): reconfiguration "in four steps, (i) stake recalculation, (ii) ready new
  committee, (iii) End-of-Epoch, ..."; the epoch ends once 2f+1 End-of-Epoch messages are ordered;
  "383 epochs changes" in production. `[READ, grep of §1 and §4 lines only]`
- DG: parameters can change "epoch-by-epoch"; leader schedules change at a committed *pivot* slot,
  with safety "for any update rule that reads only the pivot's history" (§4 Mechanism 2). `[READ]`
- BB: the guard layer removes a blame set and "re-establishes a new (smaller) core validator set
  with reconfigured thresholds" by synchronous Byzantine agreement (§2.2, §4). `[READ]`
- Coglio, McCarthy, 2504.16853 (AleoBFT, a certified Narwhal/Bullshark-style DAG): a formal model
  "with dynamic stake, where participants can join and leave at every block", with a
  machine-checked non-forking proof (ACL2 according to QXS §7; safety only). `[READ, abstract only]`

### 4.4 Consensus-free transactions in the Mysticeti line

- Mysticeti-FPC (MY §IV): owned-object transactions are voted on inside blocks; a transaction is
  *certified* with 2f+1 votes, may be *executed* after one round, and is *final* with 2f+1
  certificate patterns or one certificate pattern inside a committed block; mixed transactions wait
  for consensus (§IV-C). A client that equivocates locks its object until the epoch ends (§II-A
  "equivocation tolerance", §IV-D). `[READ]`
- MY §X: "as the latency of consensus under low load shrinks (now 0.5s) the latency advantages of
  the fast path diminish. It is an open industrial question whether use cases that require low
  latency justify the complexity of dual path systems going forward". `[READ]`

---

## 5. Equivocation handling and accountability

| | Evidence in the DAG | What is done with it | Who can be named |
|---|---|---|---|
| BC | two incomparable p-blocks (Def. 4.2); a non-well-formed, invalid or non-repelling p-block (§4.1, §5.2) | blocks kept as proof; excluded from the PO-Log by `node(b) ∉ byz(⌊b⌋)`; new blocks of known Byzantines buffered until the sender acknowledges the fault (§5.3) | equivocators and malformed-block authors; **colluders cannot be proved** in finite time (§5.1) `[READ]` |
| CM | the same pair; "an equivocation by p is a volitional fault of p, to which p can be held accountable" (§4.1) | `approves` abstains on both; τ's `xsort` drops what the anchor sees as equivocating; correct blocks stop pointing at the equivocator (Def. 29, Prop. 39) | the equivocator. No theorem for more than f faults. `[READ]` |
| CC | the same pair | τ drops them (Prop. E.4); no eviction rule; removal is an amendment of P | as CM; safety threshold tunable through σ `[READ]` |
| MY | equivocating blocks both stay in the DAG | **one of them may be committed**: "even if A equivocates and one of its blocks is certified, we process it as being correct" (§II-C); at most one is certified (Lemma 5) | nothing in the protocol; stake delegation between epochs (§VIII) `[READ]` |
| BB | equivocation pairs ("self-certifying") and liveness blames, relayed among guards | guards agree on one blame set of ≥ f_c+1 core validators and reconfigure | f_c+1 per violation, for liveness too, under a synchronous guard layer `[READ]` |

`[INFERRED]` In a Mysticeti-style DAG a vote is not a message: it is the result of a depth-first
traversal of a block's references, and a correct validator's support is stable only because its
first reference is its own previous block (MY Lemma 4). So a validator that "votes twice" has either
signed two blocks for one round or signed a block without the self-link; every piece of evidence a
judge needs is one or two signed blocks. The blocklace line gives the same shape (a pair of
incomparable signed blocks). Neither line gives a forensic theorem of the kind "after a safety
violation at least f+1 validators are provably guilty" for its own protocol; BB proves one for its
5f+1 core plus guard layer.

---

## 6. Encrypted payloads, beacons, coins

- **No paper in this lane treats encrypted or sealed block payloads or an encrypted mempool.**
  `[RAN] grep -c -i -E 'encrypt|threshold decrypt|sealed|MEV|front-?running'` over all text files:
  the only hits in the consensus papers are Mysticeti's closing remark that FPC's vote timestamps
  "may be useful for implementing MEV protections" (§X) and a citation; the grassroots papers
  mention encryption only for private group messaging (GS §4.2).
- Coins: CM's asynchronous instance tosses a shared coin in round r+3 to elect the leader of round
  r retrospectively; each miner's share s_{p,d} is "incorporated in the payload of the d-depth
  p-block"; `combine_tosses` needs more than f+1 shares; Def. 28 lists agreement, termination,
  fairness, unpredictability; instantiation by threshold signatures (§6.2). Mahi-Mahi: a share of a
  "global perfect coin" in every block, reconstructed from 2f+1 blocks of the certify round.
  Steelhead: a coin only on every k-th round; unpredictable "until n − f authorities have
  contributed". DG: the coin "introduces no measurable overhead" (in simulation, crypto stubbed). `[READ]`
- No randomness beacon as a product, and no chain-owned threshold key, in any of these papers.

`[INFERRED]` The asynchronous members of both families already carry one threshold share per block
and open a value when a quorum of blocks of a given round exists. That is the same message shape as
pqois's "release shares bound to (round, digest) carried on votes", so a pqois beacon derived from
released keys could double as the leader coin of an asynchronous fallback (Steelhead's design) with
no extra messages. The papers assume threshold signatures; whether pqtr's release primitive meets
Def. 28's unpredictability is a question for the pqtr lanes.

`[INFERRED]` **When may a share be released?** (for L19 to check). In Cordial Miners and CC, once a
leader b is final, τ(b) is fixed for good (CM Prop. 9; CC Prop. E.7) and it orders everything in
[b]; the release condition "leader final" therefore fixes the position of every transaction being
opened. In pipelined Mysticeti a slot can be directly committed while slots in the two preceding
rounds are still undecided (the output stops at the first undecided slot, and those slots' anchors
lie *after* the committed slot, MY §III-B). Whether the earlier slots end up committed or skipped
can still be influenced after the later slot's content is known. So in a Mysticeti-style DAG shares
should be bound to the *sequenced prefix* reaching the slot, not to the slot's direct commit.

---

## 7. Mechanized proofs

| Design | Tool | What is proved | Source |
|---|---|---|---|
| Mysticeti with a modified round-jump rule, one leader per round | Rocq, refinement to LiDO-DAG; 6,271 lines beyond LiDO-DAG; "two persons in two months" | Thm. 1 safety (`mcommit_safety`), Thm. 3 weak liveness, Thm. 4 strong liveness after max{GST+∆, GCT}, Thm. 5. Liveness assumes timely delivery of a vertex with its predecessors (App. B.1, third group), which SF §7 criticises. Also the counterexample to unmodified Mysticeti and the finding that Sui's implementation is susceptible | QXS `[READ: abstract, §1, §2 model, Thms. 1–5, §5 effort, App. B.1]` |
| Narwhal, Bullshark, Sailfish | Coq (LiDO-DAG, PACMPL 2025) | safety and liveness; "the first mechanized liveness proofs of any DAG-based protocol" | `[READ, abstract and citations in QXS §1, DG §8; paper downloaded, not read]` |
| DAG-Rider, **Cordial Miners**, Hashgraph, eventually-synchronous Bullshark, an Aleph variant | TLA+ with TLAPS | **safety only** (§2: "We do not focus on liveness"); ordering is abstracted to a "wave-DAG" whose edges are the ratification relation (§3.2); 633–3,316 obligations per module; 14 person-months | Bertrand et al. 2407.02167 `[READ: abstract, §2 scope, §3 Byzantine model, §3.2, Table 1]` |
| Twelve uncertified-DAG configurations incl. Cordial Miners (both variants), Mysticeti, Mahi-Mahi, BlueBottle, Orcaella, Nemo-Nemo; also Bluestreak and FinWhale | Lean 4 + Mathlib, ≈ 125,000 lines (40,000 of them concrete executions); "AI agents produced most of the proofs"; statements kept in proof-free files reviewed by hand; three standard axioms | atomic broadcast (agreement, integrity, validity, total order, prefix consistency) per configuration; composition theorem; equivalence of each published commit rule to its configuration "except possibly where VOTE breaks ties among an equivocating leader's blocks". Stake and transaction deduplication not modelled; the Rust code is not linked to the Lean model | DG §5, §9 `[READ]`; repo `github.com/gdanezis/lean-dag` |
| Steelhead | Lean 4, ≈ 21,000 lines on the same repository; no `sorry` | safety and liveness with the base protocols' clauses as hypotheses | Steelhead App. C `[READ opening]` |
| AleoBFT-style certified DAG with dynamic stake | ACL2 | non-forking with participants joining and leaving at every block | 2504.16853 `[abstract only]` |
| Hashgraph | (Crary 2021) | safety and liveness | cited in QXS §7 `[citation only]` |
| Blocklace CRDT (BC), CM's τ with `approves`/`xsort`, Constitutional Consensus, Morpheus | none found | | `[RAN]` three Kagi searches (titles in §9); `[INFERRED]` DG's "Cordial Miners" row is CM's wave shape on a Mysticeti-style DAG (self-parent, at most one parent per author, depth-first votes), not the blocklace's approve / two-tips / repelling machinery |

---

## 8. Tables for pqois

### 8.1 What pqois should adopt, with the theorem or number that justifies it

| Adopt | Justification |
|---|---|
| An uncertified DAG: one signed block per validator per round, votes and certificates implicit | MY §I: "a single signature generation and verification per block"; CM Def. 14. With a large signature this is n verifications per node per round and no aggregation. `[READ]` A certified DAG needs 2f+1 signatures per block (MY §I (3)). |
| Starfish's Push pacemaker rules (A2, C3, B2), or QXS's round-jump rule, from day one | Unmodified Mysticeti is not live (QXS §3 counterexample; Sailfish App. D); CM Prop. 38 has the same unproved step (SF §4). `[READ]` |
| A specified block synchroniser (push of history, or Beluga) | Shoal++ §8.3: 1% egress loss on 5 of 100 nodes → 10× Mysticeti latency; SF §8.4: pull under attack 32–37 s p50 against 1.6–2.1 s with push; Beluga's pull induction attack. `[READ]` |
| Sparse metadata by hashes and ordinary signatures only (Bluestreak), not multi-signature compression | Bluestreak: 13 KB → ≈ 320 B per block at 400 validators with no multi-signatures; SF: BLS compression costs 5.8–8.3 vCPUs and is unavailable without pairings. `[READ]` `[INFERRED]` With a 2.4 KB (ML-DSA-44) to 7.9 KB (SLH-DSA-128s) signature per block (sizes from FIPS 204/205, from memory, not re-read), the signature equals or exceeds the whole 2.5–3.8 KB ancestor list at n = 100. |
| Block validity = signature, self-link first, ≥ 2f+1 previous-round references, at most one parent per author | MY §II-C; Lemma 4 depends on the self-link; DG §2 adds the one-parent-per-author rule. `[READ]` |
| Epoch boundary = a committed decision; hand-off by a supermajority of the old set signing the new constitution | MY §IV-D; CC §5 (coronate blocks, Thm. H.1). `[READ]` The coronate set is the one place a compact post-quantum certificate is actually needed. `[INFERRED]` |
| Membership and *parameters* (set, threshold, timeout) amended by one rule, at most one amendment per epoch, joiners must consent | CC Def. 2.1, §4, Def. 5.1. `[READ]` |
| Removal of a misbehaving validator as an ordered, epoch-boundary event, never a local reaction | BC §4.3 and §5 (predicate over a block's closure); CC has no eviction rule; BB removes a blame set by agreement. `[READ]` |
| Evidence format for the judge: a pair of signed blocks by one author for one round, or one signed block violating validity | MY Lemma 4 and §II-C; BC Def. 4.2; BB's "equivocation pairs ... self-certifying". `[READ]` `[INFERRED]` |
| If accountable liveness is wanted, a separate synchronous guard layer | BB Thm. 13: f_c+1 named per liveness violation needs timing beyond partial synchrony, obtained from the guard layer. `[READ]` |
| A Lean 4 model taken from, or checked against, `lean-dag` | DG §5 and Steelhead App. C; DG found bugs in three published protocols this way. `[READ]` |
| Leader reputation at commit boundaries | HammerHead: 2× latency, +40% throughput with 33 of 100 faulty; MY §III-C adopts it. `[READ]` |
| Release condition tied to the sequenced prefix | §6 above. `[INFERRED]` |

### 8.2 What pqois should not take, or should take with eyes open

| Avoid / qualify | Why |
|---|---|
| Calling pqois "grassroots" | GS §2.1 and AT §4.1: one validator set and one ledger are the named counterexamples. `[READ]` |
| Morpheus / Autobahn style lanes with proofs of availability | they assume O(κ)-size threshold signatures (Morpheus §2). `[READ]` |
| Several leader slots per round as a latency feature | MY's own evaluation uses 2; SF fn. 2 sees no gain in theory or practice; QXS's proof covers one leader per round. `[READ]` |
| An owned-object fast path by default | MY §X calls its worth "an open industrial question" now that consensus is ≈ 0.5 s; it costs an epoch-change bit, object locks until epoch end on client equivocation, and a separate safety theorem (MY Thms. 5–8). `[READ]` |
| Mysticeti's equivocation policy if accountability matters | it commits an equivocating author's certified block "as being correct" (§II-C); CM/CC drop both. `[READ]` |
| CC's membership theorem as sufficient for a staked chain | Lemma H.2 is two sentences and assumes every constitution in the sequence is safe; no long-range treatment, no stake. `[READ]` `[INFERRED]` |
| Reading paper latencies as end-to-end numbers | CM and CC have no measurements; DG's are simulated with cryptography stubbed. `[READ]` |

---

## 9. Answer to the cold question

**What the blocklace line proves.** BC proves convergence properties of a datatype, not consensus:
the blocklace is an operation-based and a delta-state CRDT, with Eventual Visibility (Prop. 5.4) and
Finite Harm (Prop. 5.5) in an asynchronous model with a fixed node set, under a node-liveness axiom.
Cordial Miners proves Byzantine atomic broadcast for n ≥ 3f+1 with an adaptive adversary (Thm. 13):
in eventual synchrony with wavelength 3, a deterministic leader and a timeout > ∆ (good case 3
rounds, expected 4.5); in asynchrony with wavelength 5 and a shared coin (good case 5, expected
7.5); O(n) amortized communication in the good case, O(n²) worst; one signature per block, no
certificates. Its eventual-synchrony liveness step is assumed rather than proved (SF §4), and it has
no implementation. Constitutional Consensus proves single-epoch safety and liveness (Thms. E.1,
E.10: safety for any f < n given σ = (n+f)/2n, liveness for f < n/3, 3δ after GST in the good case,
O(n) amortized under load), correctness across amendments of (P, σ, ∆) (Thm. H.1) and the grassroots
property (Thm. I.2), all on paper, with no measurements.

**Against Mysticeti-class DAGs.** Proven properties are the same kind (atomic broadcast at 3f+1
under partial synchrony, 3 message delays per leader) but Mysticeti assumes static corruption per
epoch, puts a leader in every round, keeps (and may commit) an equivocating author's certified
block, and its liveness needed a repair. On evidence the Mysticeti line is far ahead: Rocq and
Lean 4 proofs, and measured numbers (0.5 s at over 200k tx/s with 50 validators on a 13-region WAN;
650 ms p50 with 137 validators in production; ≈ 470–530 ms p50 at 100 validators in Starfish's
testbed). The only measurements of Cordial Miners are third-party and for the asynchronous variant
(1.5 s at 10 nodes, 2.6 s at 50). One leader per three rounds costs Cordial Miners about one round
of median latency against Mysticeti in Dugong's simulation.

**What the grassroots papers offer that the Mysticeti line does not.** (1) A protocol-internal rule
for *who decides* a membership or parameter change and a theorem covering the hand-off, including
the supermajority threshold and the timeout as amendable parameters; the Mysticeti papers say only
that an epoch ends at a commit and leave the decision to a staking contract. (2) A definition under
which state that concerns only some parties is never ordered globally at all (atomic transactions
among the participants; Flash for payments), and a clean statement of what that costs (no fault
model yet, local trust). (3) Equivocation treated as a predicate over a block's own past, with both
equivocating blocks excluded from the output, which is the better base for accountability. (4)
Quiescence when idle. What they do not offer is anything pqois can run as is: no stake, no
long-range analysis, no measurements, public-key recovery and (in the optimised variants) threshold
signatures assumed.

---

## 10. What I did not read

- Proof appendices of Mahi-Mahi, Starfish (beyond theorem statements), Bluestreak, BlueBottle,
  FinWhale, Shoal++, Sailfish (App. C), Autobahn, Morpheus §5–§6 proofs, Flash proofs.
- LiDO-DAG (PACMPL 2025): downloaded, only its abstract and others' citations read.
- Shoal (2306.03058), Bullshark (2201.05677): downloaded, not read; used only through other papers.
- The federation paper (2505.02208v6): abstract, introduction, architecture paragraph, Thm. 8.8 and
  the limitations list; its fairness proofs are not relevant here and were skipped.
- Grassroots Flash, Grassroots Social Networking, Grassroots Architecture for Digital Democracy
  (2404.13468), Grassroots Currencies (2202.05619): only statements located by search in the first;
  the others not read.
- 2604.25596, 2510.15747, 2602.06934, 2609.06231 (2026 Shapiro papers), 2504.16853 (ACL2 dynamic
  stake), 2608.21935 (SoK on verified consensus), Odontoceti, Sharpedo, FinWhale: abstracts only.
- Orcaella (2607.04789), Nemo-Nemo (2604.08914), Black Marlin, S-Minnow (2608.18029), Lifefin
  (2511.15936), Raptr, Angelfish, Sailfish++, "DAGs for the Masses": seen only as citations.
- Sui Lutris: only the reconfiguration lines found by search.
- The `lean-dag` repository itself (I fetched only `docs/related.md`, 51 KB, and searched it for
  "Cordial"); the breadstuffs Lean and Rust (repo lanes).
- Of the six August notes I read READING-BLOCKLACE (§0 lead, §2, §3, §5, summary) and
  READING-DAG-BFT (§0, §2.1–2.3); the other four only by `grep`.
- I stopped following successors when new papers stopped changing §8.

## 11. Searches run, files added

Kagi (7 queries, none containing names or paths): the LiDO-DAG Mysticeti title; "Lewis-Pye Shapiro
2026 grassroots consensus arXiv blocklace"; "uncertified DAG BFT 2026 arXiv consensus latency
Mysticeti successor"; "formal verification DAG-based BFT consensus TLA+ Ivy Isabelle ... mechanized
proof"; "blocklace formal verification mechanized proof Lean Coq Isabelle TLA+"; "Shapiro grassroots
2026 arXiv consensus blocklace new paper ..."; "\"Cordial Miners\" liveness proof gap round
advancement pacemaker uncertified DAG".

Added to `~/paperbin/` (each `.pdf` with its `pdftotext -layout` `.txt`):

- `2025-almeida-shapiro-blocklace-byzantine-repelling-universal-crdt-2402.08068`
- `2023-keidar-naor-poupko-shapiro-cordial-miners-2205.09174`
- `2025-lewispye-shapiro-morpheus-consensus-2502.08465`
- `2024-shapiro-grassroots-systems-concept-examples-implementation-2301.04391`
- `2023-lewispye-naor-shapiro-flash-asynchronous-payment-system-2305.03567`
- `2026-lewispye-shapiro-volition-guarded-multiagent-atomic-transactions-2604.25596`
- `2026-qiu-xiao-shao-mechanized-safety-liveness-mysticeti-lido-dag-sp26`
- `2025-qiu-xiao-shin-shao-lido-dag-verifying-dag-consensus-pldi25`
- `2025-bertrand-ghorpade-rubin-scholz-subotic-reusable-formal-verification-dag-consensus-2407.02167`
- `2026-danezis-kokoriskogias-sonnino-dugong-composing-uncertified-dag-consensus-2611.27473`
- `2026-deangeli-jovanovic-kokoriskogias-legner-sonnino-steelhead-2609.30163`
- `2026-vandervos-sonnino-tsimos-jovanovic-kokoriskogias-bluebottle-accountable-recovery-2511.15361`
- `2024-jovanovic-kokoriskogias-kumara-sonnino-tennage-zablotchi-mahi-mahi-2410.08670`
- `2025-arun-li-suripayer-das-spiegelman-shoal-plus-plus-2405.20488`
- `2026-zhang-kokoriskogias-kichidis-koshy-tian-sergey-sonnino-beluga-block-synchronization-2511.15517`
- `2025-giridharan-suripayer-abraham-alvisi-crooks-autobahn-seamless-bft-2401.10369`
- `2024-malkhi-stathakopoulou-yin-bbca-chain-2310.06335`
- `2023-tsimos-kichidis-sonnino-kokoriskogias-hammerhead-leader-reputation-2309.12713`
- `2026-ladelsky-friedman-finwhale-two-round-dag-2606.26292`

Not added by me: Mysticeti (a copy named `2025-babel-et-al-mysticeti-uncertified-dags-2310.14821`
appeared in paperbin while I worked, from another lane). Sailfish (2024/472), Starfish (2025/567)
and Bluestreak (2026/898) are in the ePrint mirror and were read from there.

WANTED.md: nothing appended; every ePrint paper I needed was in the mirror.

Other local sources: `~/dev/breadstuffs/pdfs/` holds copies of the blocklace, Cordial
Miners, Mysticeti, Grassroots Systems, Grassroots Flash, Sui Lutris, Shoal, Shoal++, Bullshark,
DAG-Rider and Narwhal PDFs (pointed out by a sibling lane after I had fetched the arXiv copies).
