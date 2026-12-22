# Consensus in 2026: what is new, mid-2025 to December 2026

2026-12-21. Literature survey for ember, who knows the field to 2024 and asked: "i do wonder about, like, signatureless consensus? or what the absolute latest in consensus algs are". This file assumes PBFT, HotStuff, Tendermint, Narwhal/Bullshark/Mysticeti, Simplex, asynchronous BA, BFT forensics and the classical lower bounds. It covers only what is new, and what each new result means for pqois architecture v2 (`docs/design/architecture-v2.md`).

**Builds on, does not repeat:**
- `docs/prior-art/E-lit-mcp-simplex-sigfree.md` (E): Generic Simplex signature-free, Simple-IT, Quantum Cadence, Cadence, Anza MCP, Prefix Consensus, Alpenglow v1.2 and Quantumglow, DQS, QUASI, with a protocol table.
- `docs/prior-art/F-lit-pq-certificates-accountability.md` (F): post-quantum certificates, Dovetail, Aerie, leanXMSS, forensics.
- `docs/prior-art/D1-lit-blocklace-grassroots-dag.md` (D1): Cordial Miners, Constitutional Consensus, Mysticeti and its successors.
- `docs/landscape/02-consensus-scalable.md` (LS-02): lower bounds including ePrint 2026/479, subquadratic and asynchronous results.

Where one of those already states a fact, this file points to it.

**How it was read.** Six reading lanes, one per theme, read primary sources on 2026-12-21; this file assembles them.
- Every claim carries a tag. `[READ …]` gives what was read, with pages read over total where known. `[ABSTRACT]` means abstract only. `[SNIPPET]` means a search result or a secondary source. `[INFERRED]` means our reasoning, checked by nobody.
- Kagi was rate-limited all day (HTTP 429). Search used the arXiv API, arXiv abs pages, the local ePrint mirror's catalogue and a few web searches.
- Papers are in `~/paperbin/` (new ones listed in §12) or the local ePrint mirror (`~/archive/IACR-eprint-mirror/YEAR/NUMBER.pdf`).

Notation:
- n members, f Byzantine, c crashed; p is a fast-path fault budget.
- δ is the actual delay and Δ the known bound.
- "Good case" means a correct leader and GST = 0.
- "IT" means information-theoretic: sender-authenticated channels (pairwise MACs in practice) and no transferable signatures.

---

## 0. The year in twelve points

1. **Signature-free BFT caught up with signed BFT on every good-case axis** (§1).
   - 3δ at n = 3f + 1: Forget-IT, then Uniform Adopt-Commit as a simpler proof.
   - 2δ at n = 5f − 1: Floor-IT, which refutes the 2021 conjecture that two-round signature-free broadcast needs 5f + 1.
   - Signatures now buy only transferable evidence, plus at most a view-change constant: 7Δ is proven at 3f + 1, and a blog claims 3Δ + 2δ with synchronized clocks.
2. **Forensics for a signature-free core is already a published theorem.** It is the closed-box "ratifier" of ABC and ABC++ (ePrint 2025/1277). After the inner protocol decides, each member signs one post-decision message, and two conflicting quorums of those convict their intersection. For pqois this one signed message can be the receipt, the forensic evidence and the carrier of the release share at once (§1.3).
3. **Two-round commit is settled in the hybrid f + c model** (§3).
   - Under the full budget it costs n ≥ 5f + 3c − 1, and that is tight: Orcaella v3, Thm 51 and Thm 7.
   - As an optimistic fast path it costs exactly Hydrangea's bound, now met by Optimal-Hydrozoan.
   - At pqois's n = 3f + 2c + 1, three rounds is optimal under the full budget, and a fast path that survives ⌊c/2⌋ faults (⌊c/2⌋ + 1 at the bound) is free.
4. **Alpenglow's "20 + 20" is liveness under a network assumption** (Assumption 3, Rotor non-equivocation), not a partial-synchrony guarantee. Hydrangea, Minimmit and Hydrozoan say so, and Alpenglow v1.2 concedes it (§3).
5. **Post-quantum consensus split into overlays and replacements** (§2).
   - Overlay: Solana SIMD-0772 (opened 16 Dec 2026, draft) adds a list of ML-DSA-44 finality votes after Alpenglow finalizes, safe-only, with a two-epoch 60% rule.
   - Replacement: Quantumglow, Quantum Cadence, and Ethereum's EIP-8530 / EIP-8558 remain papers or drafts. Ethereum scheduled only key registration (EIP-8483) for Hegotá, and declined FOCIL for it on 10 Dec 2026.
6. **Aggregates that name every signer exist, but not with quantum-ROM proofs.**
   - Dovetail (lattice, 106–117 kB, transparent) and the new binary-field leanVM (hash-based, about 250 KiB for 1,300 XMSS signatures) both put every (key, message) pair in the statement.
   - They are the only escape from the Ducros–Loss–Rambaud Ω(n·t) bound that keeps every member counted.
   - Neither has a quantum-ROM soundness proof. leanVM's Lean 4 proof is in the classical random-permutation model.
7. **Uncertified DAGs went hybrid, composable and machine-checked** (§5): Hydrozoan, Orcaella, Barnacle, Dugong and Steelhead, with Lean models in one shared repository.
   - Three robustness gaps were closed: Mysticeti liveness after GST, pull-synchronization attacks, and bounded memory (Lifefin).
   - S-Minnow was withdrawn from arXiv after Dugong exhibited a safety violation.
8. **Mechanized consensus proofs became cheap; checking their statements became the hard part** (§8).
   - Machines generate the proofs and people audit only the statements.
   - The mechanizations found false lemmas in the Tendermint and Simplex papers, an agreement violation in Fast Tendermint's first pseudocode (missed by its first Quint model), and bugs in Black Marlin and S-Minnow.
   - Signature-free Generic Simplex is still unmechanized.
9. **Accountability split into two evidence classes** (§6).
   - Safety evidence is unconditional.
   - Liveness evidence is majority accusation, and is sound only if f < n/2 and fewer than half the periods are asynchronous (Accountable Liveness, CCS 2025). Selective silence toward f or fewer peers can never be convicted (Vigil).
10. **After a safety violation, rollback is unavoidable and proportional to a slow-network bound Δ\*** (Lewis-Pye–Roughgarden, AFT 2025). Separately, "Too Late to Slash" proves that a coalition at quorum size equivocates at no risk when the chain itself enforces the penalty. Both bear on pqois: release cannot be rolled back, and only outside enforcers count (§6).
11. **Permissioned-to-proof-of-stake became a closed-box compiler that adds accountability** (Komatovic et al.). Long-range defence was reduced to its necessary parts: key evolution, and a sign-off on exit (Nieto–Neu–Ren). Both are templates for an instance's succession rule (§7).
12. **Still missing.** No paper combines post-quantum consensus, multiple proposers and proposals sealed until decision. No signature-free protocol exists in the hybrid f + c model (§1, §4, §10).

---

## 1. Signature-free and signatureless agreement

E §0–§3 has Generic Simplex (arXiv 2609.32985: n ≥ 3f + 1, 3δ, view timer 7Δ; Fast VA at 5f + 1, 2δ) and Simple-IT (2606.14404) read in full. They are not repeated here. Corrections to E are marked **(corr.)**.

### 1.1 The partially synchronous protocols that closed the gap

**Floor-IT: Information-Theoretic BFT in Partial Synchrony with Two-Round Good-Case Latency and Optimal Resilience.** Abraham, Efron, Komatovic, Ranchal-Pedrosa. ePrint 2026/1496, revised July 2026.
- **Result.** Deterministic single-shot Byzantine agreement at n = 5f − 1 (f ≥ 2).
  - Sender-authenticated channels only; no signature anywhere, view change included.
  - Full-information adaptive adversary.
  - Good-case and robust good-case latency 2δ; view length 2Δ + 2δ.
  - O(n²) messages of O(1) words per view; O(1) persistent words under crash-recovery.
- **What changes.** 5f − 1 is the two-round threshold *with* signatures (Abraham–Nayak–Ren–Xiang 2021, Kuznetsov–Tonkikh–Zhang 2021), so dropping signatures costs nothing at the two-round point. It refutes ANRX's conjecture that two-round signature-free broadcast needs 5f + 1. Its Table 1 is a census of 2δ protocols and which of them reach 5f − 1: ANRX, KTZ and Banyan do; Kudzu, Alpenglow and Minimmit do not.
- **(corr.)** E §10 lists the "Two-round IT chained BFT at n = 5f − 1" blog post as having no paper. Floor-IT is the paper for the *single-shot* protocol. It cites the blog as its ref. [6] and notes that the blog does not prove O(1) storage. The *chained* state-machine-replication version is still only that blog post.
- **What the abstract hides.**
  - "Optimistically responsive" is about commit latency only. Pseudocode line 24 evaluates the view-exit rules only when the timer reaches 2Δ, so consecutive view entries are at least 2Δ apart even with honest leaders. Run as SMR, it gives at most one block per 2Δ. Quintus §3 makes the same critique.
  - The O(1)-storage model assumes lossy links with indefinite retransmission, and crashed correct parties recovering before GST.
- `[READ ~8/30 pp: §1, §2, Tables 1–2, pseudocode lines 24, 44–67; proofs (§4) not read]`

**Quintus: Two-round Good-case Information-Theoretic BFT for n = 5f + 1.** Liu, Malkhi, Nayak, Shrestha. ePrint 2026/1520, revised October 2026.
- **Result.**
  - Quintus-Fixed: synchronized clocks, fixed 3Δ views (Thm 1).
  - Quintus-Responsive: worst-case view 2Δ + 2δ, optimistic gap 2δ between views (Thm 2).
  - Both 2δ good case and O(n²) messages per view.
- **What it offers.** Quintus-Fixed fits in one figure (Fig. 1): propose, vote, notify at a fixed time, status, with f + 1 status amplification and a commit on 4f + 1 votes. Cross-view safety holds because 3f + 1 honest locks block 2f + 1 notifies for any other value. It is the simplest correct IT BFT in this survey and a candidate for an Isabelle model.
- **(corr.)** Quintus's Table 1 gives Forget-IT a view length of 4Δ + 3δ and marks it "inferred"; E repeats that figure from Simple-IT's table. Forget-IT's own Thm 3 proves **7Δ**.
- No crash-recovery model, no storage bound, paper proofs. `[READ ~10/20 pp: §1–4.1, Table 1, Fig. 1, lemma statements]`

**Forget-IT: Optimal Good-Case Latency for Information-Theoretic BFT.** Abraham, Das, Efron, Komatovic. ePrint 2026/355, revised August 2026.
- **Result.** n = 3f + 1, deterministic, full-information adversary.
  - Robust good-case latency 3δ; view length 7Δ (Thms 2–3).
  - At most 9 broadcasts per correct party per view; O(1) persistent words.
  - Before it, the best IT protocol was TetraBFT at 5δ good case and 7δ robust.
- **How it works.** "Guards" plus a three-level echo; each level may send one value and then one wildcard SAFE.
- **Limits.** Single-shot (extension to atomic broadcast is stated without proof). Weak validity. The adversary may crash correct parties only before GST.
- `[READ ~17/45 pp: §1–3, §4.2, Thms 2–3; formal proofs (App. A) not read]`

**Optimal Signature-Free Consensus Made Simple (Uniform Adopt-Commit, UAC).** Fernández-Pinto, Bravo, Chockler, Gotsman. OPODIS 2026, arXiv 2611.41761.
- **Result.** UAC is adopt-commit with two additions:
  - a fast path: 2δ when all inputs agree, 3δ otherwise;
  - "uniformity": any value a correct party adopts is eventually adopted by all, so parties locked on different values learn of each other and unlock.
- Repeating UAC under a manager that keeps at most two instances alive gives consensus at n ≥ 3f + 1 with 3δ good case (Thm 8), O(n²) messages per view (Thm 11) and **O(n) words** of storage (not O(1)).
- **What the abstract hides.** Its "O(Δ)" post-GST latency (Thm 9) is, with the paper's constants, GST + 16δ + 31Δ + 10ρ (ρ = O(Δ), the retransmission period). View timers are 13Δ + 3ρ.
- The authors argue robust good-case latency is the wrong metric, because the O(Δ) wait to enter a view dwarfs it. Their Fast TetraBFT (DISC 2026, arXiv 2606.03754) reaches 3δ only in view 0 and has O(nΔ) post-GST latency, as their own Table 1 says.
- The contribution is modularity: "adopt several values, plus uniformity" is the cleanest abstraction to mechanize.
- `[READ §1, §6.3 Thms 7–11, §7, Table 1; §3–5 and App. B not read]`

**IT-Kuplex.** Abraham, Das, Efron, Komatovic, Stern. Decentralized Thoughts blog, 5 Jun 2026. Blog post only, no paper.
- **Claim.** With synchronized clocks and "aged quorums" (messages timestamped at least Δ earlier): robust 3δ with view length 3Δ + 2δ at n > 3f, and 3Δ + δ at n > 4f.
- The post itself notes that skip quorums can grow without bound in extreme executions.
- If the claim holds, the IT view-change penalty at 3f + 1 shrinks to one δ over signed Simplex. There is no proof to cite.
- `[READ blog theorem and protocol text]`

**Vantage: Availability-Graded Broadcast for Signature-Free BFT.** Polyanskii (IOTA Foundation). arXiv 2608.16504v2, Aug 2026.
- **Design.** Signature-free SMR over hash-linked author lanes at n ≥ 3f + 1. Each proposal pairs a quorum-acknowledged "core" with an optimistic "tip".
- **Latency.** The core seals in 2δ (all n first responses support it) or 3δ (READY path). A block is admitted one delay after publication, with no reliable broadcast and no availability vote; the paper claims this is a first without signatures. Failed views go to a per-view IT HotStuff resolver.
- **Measured.** 100 parties on an emulated 10-region WAN: about 268k tx/s, p50 0.49 s at 250k offered tx/s.
- **MAC cost (useful for pqois).** About 9% CPU, 16-byte tags, under 0.1% of bytes at saturation.
- **§8 limits.** "no constant general failed-view latency is claimed"; evidence is retained forever; a Byzantine author can spoil any tip; paper proofs.
- `[READ ~25/65 pp: §1, §2, §8]`

**Optimistic Reliable Broadcast in Three Steps.** Polianskii. arXiv 2610.05445, Oct 2026.
- **Lower bound (Thm 1.1).** For 3f + 1 ≤ n < 4f, any deterministic signature-free reliable broadcast with two-step delivery under b ≥ n − 3f faults has totality of at least 3 steps, even with an honest broadcaster.
- **Matching construction.** "Paired witnesses" achieves (2, 3, 3) with about 5n² messages, adaptive security, tight for n ≥ ⌈(10f − 3)/3⌉.
- **Errata elsewhere.** Opt-RBC, Sailfish++'s broadcast, is (2, 4, 4). Its corrected arXiv v4 (May 2026) adds an ack layer to fix a termination bug in the CCS 2025 version. Simple-IT v2 (Oct 2026) also "fixes a number of correctness issues". E read the corrected versions of both.
- `[READ abstract, §1, Thms 1.1–1.2, Cor. 1.3]`

**Where the signature-free frontier stands (Dec 2026)** `[READ via the papers above]`:

| n | Best good case | Best proven view length | Optimal? | Storage |
|---|---|---|---|---|
| 3f + 1 | 3δ (Forget-IT, UAC; Generic Simplex 1/3-VA as SMR) | 7Δ (Forget-IT; Generic Simplex 7Δ); blog claims 3Δ + 2δ | latency yes (the ANRZ bound covers signed protocols too) | O(1) (Forget-IT), O(n) (UAC) |
| 5f − 1 | 2δ (Floor-IT, single-shot) | 2Δ + 2δ, but entries 2Δ apart | latency and resilience, yes | O(1) |
| 5f + 1 | 2δ (Quintus, Generic Simplex Fast VA) | 2Δ + 2δ responsive / 3Δ fixed | not in resilience | not bounded |
| 3f + 2c + 1 (hybrid) | **nothing found** | — | — | — |

No lower bound separates IT view length from signed view length. E's "7Δ cost of signature-freedom" (E §1) belongs to 1/3-VA and Forget-IT, not to the setting `[INFERRED]`. None of these protocols has a mechanized proof (§8).

### 1.2 Signature-free *transactions*: O'Grady–Policharla

**Short Signature-Free Transactions in Byzantine Consensus.** O'Grady, Policharla (Commonware). arXiv 2612.07696, 4 Dec 2026.
- **Model.** Partial synchrony, n ≥ 5f + 1, static adversary, trusted setup of user–validator MAC keys (in practice non-interactive key exchange). Validators still sign their own protocol messages.
- **Mechanism.**
  - A user tags a transaction with n truncated PRF tags of t bits; the proposer forwards to each validator only its column.
  - Each Simplex vote lists the transactions that validator rejects.
  - An entry is decided by n − f matching votes, or by the next proposer's notarization, accepting on 2f + 1 approvals. Lemma 6 shows the two paths agree, which needs n − 3f ≥ 2f + 1.
- **Theorem 2.** Consistency, liveness, and input authenticity with error negl + Q·Pr[Bin(n − f, f·2^−t) ≥ f + 1].
- **Sizes.** 13-bit tags at n = 256 (7 bits if tags are bound to the proposer), so 416 B or 224 B per transaction against 2,420 B for ML-DSA-44.
- **Relevance to pqois** `[INFERRED]`.
  - The pattern "a per-validator payload in the vote, made canonical by the next proposal" carries over to any vote-borne payload.
  - But a MAC-submitted item is not attributable to its submitter, so no later judge can check who authorized it.
  - And 5f + 1 conflicts with pqois's resilience target.
- `[READ all 14 pp]`

### 1.3 What is signed, and the accountability consequence

E §3 and F §4.1 have the baseline: with MAC-only votes, Sheng et al.'s forensic support is d = 0, so a judge can convict nobody. Generic Simplex never uses the words "accountab", "slash" or "light client" (E §2). New this year:

**Scalable Accountable Byzantine Agreement and Beyond (ABC++).** Civit, Collins, Gramoli, Guerraoui, Komatovic, Vidigueira, Zarbafian. ePrint 2025/1277 (IEEE S&P 2026).
- **The mechanism.** A "ratifier" composes after *any closed-box* agreement or reliable broadcast. On a pre-decision v, each process signs ⟨step, SUBMIT, H(v)⟩ and confirms only on a quorum of these. Two conflicting quorum certificates convict their intersection (Alg. 2, Thm 2). It costs one round.
- **Versions.** The "scalable" version samples the SUBMIT committee by VRF, convicts about λ/3, and assumes a 1-delayed adaptive adversary. The paper notes the unsampled version is "a single round of all-to-all communication where parties sign and broadcast their value". That is ABC (JPDC 2023): quadratic, strongly adaptive, n/3 culprits.
- **Not to adopt.** The sampled variant.
- `[READ abstract, §1, §3 model, §4 with Alg. 2 and Thm 2; §5 not read]`

The inner protocol is closed-box, so **the ratifier already gives forensic support to a signature-free core**. pqois `limits.md` lists "no published forensic theorem covers Simplex … decide which fallback messages are signed" as open. ABC/ABC++ answers it, provided the theorem is stated at the ratifier `[INFERRED]`.

**The minimal signed split for a pqois instance** `[INFERRED from ABC §4, L19's share rule, Sheng et al.]`:
- **Agreement.** Run a MAC-only protocol: Generic Simplex 1/3-VA, Forget-IT or UAC at 3f + 1; Floor-IT or Quintus at the 5f thresholds.
- **One signed message.** After deciding locally, each member signs and broadcasts ⟨CONFIRM, instance, height, digest⟩ carrying its release share. A quorum q = n − f − c of CONFIRMs is three things at once:
  - (a) the signer-naming receipt;
  - (b) forensic evidence: two such certificates for one height meet in 2q − n = f + 1 members (at n = 3f + 2c + 1), each of whom signed two digests for one height, which an honest member never does;
  - (c) the release carrier. L19's three conditions hold whatever the inner protocol: one binding per (instance, height), sent only after decision, threshold equal to the finality quorum.
- **Cost.**
  - One signature per member per height (Quantum Cadence uses up to two per validator per slot only for accountability, E §0).
  - +1δ to external finality and release.
  - Each CONFIRM must reach durable storage before it is sent (Mallick–Chebolu, §7).
- **What it does not give.** Accountable liveness, or any evidence about the inner protocol. Beyond f the inner protocol may stall or split, but it can never yield a CONFIRM certificate that fails to convict.
- **The catch for pqois.** The inner protocol must exist at n ≥ 3f + 2c + 1. No signature-free protocol is stated in the hybrid model (§1.1 table). Counting crashes as Byzantine forces n ≥ 3(f + c) + 1. This is the one gap between "signatureless inside" and pqois's fault budget `[INFERRED]`.

Other 2025–2026 accountability results are signature-based: "Repeated Agreement is Cheap!" (ePrint 2025/826) and accountable asynchronous MPC (ePrint 2026/1245) `[ABSTRACT]`. No 2025–2026 paper proposes a "MAC now, signature on dispute" upgrade. SILMARILS-MV (in E) is the only other non-signature route, and it is not public.

---

## 2. Post-quantum consensus

Already covered: E and F read Quantumglow (Alpenglow v1.2 §5), Quantum Cadence, DQS, QUASI, Det-QUASI and leanXMSS. Headline numbers there:
- Quantumglow: three one-time hash signatures per validator per slot, 129 Mbit/s of votes per node at n = 1,500.
- Quantum Cadence: signatures only for accountability, at most 2 per validator per slot.

### 2.1 Solana SIMD-0772, "Post-Quantum Consensus Safety"

Charlie Li, Ashwin Sekar (Anza). PR #772 on solana-improvement-documents, opened 16 Dec 2026, status Draft (front matter: created 2026-10-16). Copy: `~/paperbin/2026-li-sekar-simd-0772-post-quantum-consensus-safety-pr772-b2008b0.md`.

**Design.** An opt-in post-quantum finality signal *on top of* Alpenglow.
- **Keys.** Validators register an ML-DSA-44 key, with proof of possession, in a program-derived account. The Validator Admission Ticket (Solana's per-epoch admission check) requires keys to be unique: two vote accounts sharing a key are both excluded.
- **Votes.** A validator signs (slot, block_id) under context `ALPENGLOW_PQF` only after three things hold: Alpenglow has directly finalized the block, the validator has replayed it, and the block descends from that validator's previous such vote.
- **Proofs.** A "direct PQ proof" needs signers holding ≥ 60% of *all* admitted stake in epoch E **and** ≥ 60% in E + 1. If any epoch lacks one, verifiers stop reporting post-quantum finality for every later epoch.

**What is argued.** Safety only, on paper, against Byzantine stake below 20% per record. Two 60% quorums overlap in 20%, and the double-epoch rule carries that overlap across stake changes. The adversary may forge BLS, and Ed25519 once stake authorities have migrated. Liveness is given up. Third-party Lean 4 proofs of the intersection lemmas were posted in the PR thread.

**Relation to Quantumglow.** SIMD-0772 is not Quantumglow: "a future proposal for Quantumglow will use hash based signatures to avoid the overhead while retaining post-quantum security and liveness."

**Relevance to pqois.**
- This is a signer-naming certificate in its plainest form, a list of ML-DSA votes cast *after* decision. A release share bound to (slot, block_id) riding on it satisfies release-after-decision by construction, one round later than riding the finalize vote `[INFERRED]`.
- The two-consecutive-rosters threshold is a usable handover rule for instance succession.
- Resilience is below 20%, stake-weighted.

`[READ all 551 lines at b2008b0 + PR discussion]`

### 2.2 Ethereum: leanVM, leanConsensus, the EIPs, FOCIL

**leanVM** (specification 29 Nov 2026; formal statement Nov 2026; README fetched 21 Dec 2026).
- **Stack.** It has moved to binary fields (F_{2^64}, F_{2^128}) with Keccak-256 and WHIR/Ligerito in the proven Johnson regime, targeting 125 bits. This replaces the KoalaBear/Poseidon stack that F and EIP-8292 describe. EIP-8292's "≈124-bit classical, 62-bit quantum" figure refers to the old stack `[INFERRED]`.
- **Aggregation (§10.1).** Recursive with up to 16 children. Each public statement includes digests of sorted, deduplicated (public key, message) lists, so **the aggregate names every signer**. Write-once slots enforce coverage.
- **Proof.** A Lean 4 proof of knowledge soundness in the classical random-permutation model. Explicitly *not* proved:
  - security against quantum adversaries, for the signatures or for Fiat–Shamir;
  - soundness across recursion levels;
  - that the guest KECCAK instruction behaves like the ideal permutation.
- **README numbers (M4 Max).** 1,300 leanXMSS signatures give a 252.2 KiB proof, proved in 0.746 s and verified in 7.8 ms. 500 leanSPHINCS signatures give 362 KiB in 1.24 s. A 2→1 recursion step takes 0.158 s and gives 321.4 KiB. These supersede F's snippet (204.4 KiB, 0.38 s).
- **Inconsistency.** The README says "192-bit binary field (degree-3 tower)" and "128-bit ROM (64-bit QROM)"; the spec says |E| = 2^128 and 125 bits.
- `[READ ~250/3,335 spec lines; formal statement lines 15–30, 205–230, 625–660 of 682; README in full]`

**leanConsensus** (document dated 18 Feb 2026). An explanatory spec with no theorems: 4 s slots, justification at > 2/3 of stake, XMSS keys, aggregated proofs with a participation bitfield. Devnets run **3SF-mini**: justification targets within distance 5 of the finalized slot, or at a perfect-square or pronic distance beyond it, with FFG-style source–target–head votes. `[READ TOC, ch. 3.2, §4.3.3, §6.4–6.5]` A secondary source says 3SF-mini "may not be the final algorithm" `[SNIPPET]`.

**Decided vs proposed, 21 Dec 2026.**
- Scheduled for Hegotá: only **EIP-8483** (validator post-quantum key registration: 40 B leanXMSS key plus 40 B intended for VRF data, with proof of possession). It "activates nothing on its own".
- Still drafts:
  - EIP-8530, post-quantum Gasper with leanVM aggregation;
  - EIP-8558, post-quantum Orbit: only 6,144 large plus 2,048 sampled validators attest, so finality is agreement among the core (LS-02 §0);
  - EIP-8292, attestation aggregators.
- **FOCIL** (EIP-7805) was "declined for Hegotá on December 10, 2026" (ethereum.org). Secondary reports say the execution-client teams backed dropping it to prioritise post-quantum work `[SNIPPET]`.
- Ethereum chose nothing on fast finality in 2026. Majorum (§7) is the paper-level successor to 3SF.
- `[READ EIP headers and grepped passages; ethereum.org/roadmap/hegota via a summarising fetch]`

### 2.3 Dovetail's construction (what F did not read)

Centelles, Dao, Thaler, PDF dated 20 Dec 2026, `~/paperbin/2026-centelles-dao-thaler-dovetail-aggregation-ml-dsa-signatures.pdf`.

**Construction.** Eight stages:
1. Commit all witness bits once under an Akita lattice commitment (72,192 bits per ML-DSA-44 signature).
2. Prove both SHAKE256 evaluations per record by GKR over F_{2^128}, with Keccak states committed every 12 rounds.
3. Lift to the prime field p = 2^64 − 59.
4. Prove the module congruence A·z − 2^d·c·t1 ≡ Y (mod q) by a sum-check over F_{q^6}. The verifier computes two dot products per *distinct key*; this is why verification is linear in distinct keys.
5. UseHint and reduction.
6. Challenge sampling via Twist memory checking.
7. One bit-test sum-check absorbing 52 linear claims.
8. A single Akita opening.

**Statement.** A ParallelHash over each record's (tr_i, M_i), so every signer and message is in the statement.

**Properties.** Transparent (matrices from hashed seeds) and not zero-knowledge. Knowledge soundness rests on Module-SIS in the **classical** ROM. Proofs are 106–117 kB for any N ≤ 65,536. The prover is linear in N; the verifier is linear in distinct keys plus a polylog part.

**Relevance to pqois.**
- It handles a quorum of many instances as one flat batch, because each record has its own message. `aggregation.md` measured 100 × 31 and 1,000 × 4.
- Aggregates cannot be merged, since there is no recursion, and the verifier holds every key.

`[READ §3 opening, §3.1–3.4, §3.8: ~370/4,638 lines]`

### 2.4 ePrint 2026/479 Thm 13: who escapes it, and how

LS-02 §2 states the theorem.

**The hypotheses:**
- H1: every honest party decides.
- H2: a plain CRS, with signatures as incompressible tokens counted per signer per transmission.
- H3: a standard adaptive adversary.
- H4: partial synchrony.

It counts transmissions, so removing signatures does not escape it.

| Protocol | Escape | Post-quantum? |
|---|---|---|
| Quantumglow, DQS, QUASI, Quantum Cadence, Generic Simplex, O'Grady–Policharla, Hermes, SIMD-0772 | none: all-to-all, consistent with the bound (QUASI shrinks bytes, not counts) | yes |
| Dovetail aggregation | H2: one proof stands for q signers | heuristically: classical-ROM proof |
| EIP-8530 (leanVM) | H2 | heuristically: classical random-permutation proof |
| EIP-8558 Orbit | H1 in effect: only the core counts for finality | yes (XMSS) |
| Algorand-style sortition | H2: VRF private setup | no post-quantum VRF deployed |
| Bacho et al. (ePrint 2026/2627) | H1 (a 1 − ν fraction terminates) + H2 (trusted setup, BLS) | no |
| Feng–Mai–Tang (ePrint 2026/998) | H2 (trusted dealer) | no (discrete log) |

No 2026 paper claims subquadratic post-quantum agreement without one of these escapes.

**A claim to doubt in 2026/479 itself.** §2.2 justifies the token model partly by "standard post-quantum signatures do not currently enable compression". As of December 2026 that is false in the SNARK sense.

`[READ 2026/479 lines 245–365, 1020–1075 of 1,799; rows from abstracts and assumption tables]`

### 2.5 Finality Before Disclosure (the formal reason release must bind the digest)

**Finality Before Disclosure for Ledger Authenticators in the QROM.** Lie, Marsh (Sei Labs / Portsmouth). arXiv 2608.18605, Aug 2026.

**Model.** A game, LA-EUF, in which the adversary schedules a public pending pool, may censor without limit and corrupts adaptively. Finality is an abstract ε_fin; consensus is not modelled.

**Results.**
- **Thm 3 / Cor. 2.** In any reveal protocol where a disclosed credential can be rebound to another action, safety requires that evidence formed after disclosure be admissible with only negligible probability. Under public admission, that holds only if every eligible precursor is fixed in finalized state *before* the credential is first exposed.
- **Lemma 1.** In the QROM, finality is a classical cut, not a reset, and quantum state persists across it. For a closed target set of size K: Pr ≤ 3β_cut² + 3c·K·Q²/2^λ + 6ℓ/2^λ.
- **Thm 4.** A lifetime bound for a commit–close–reveal authenticator.

All proofs are on paper.

**Relevance to pqois.** A release share is a credential, so everything it can open must be fixed by the final decision before it is disclosed, or a censor-and-rebind attack exists. That is the two-layer round key's (round, digest) binding, stated as a theorem. Lemma 1 has the shape a QROM version of PAPER's release bound would take `[INFERRED]`.

`[READ ~620/2,782 lines: intro, Defs 1–9, Thms 2–4, Cor. 2–3, Lemma 1, limitations]`

### 2.6 Noise to ignore

**Lux LP-020, "Quasar 3.0"** (`~/paperbin/2026-lux-research-lp-020-…`) is marketing, not a result.
- Its "post-quantum identity binding" lane is BLS plus an ML-DSA rollup proved in Groth16. Both are pairing-based, and Groth16 needs a trusted setup.
- Its theorems restate quorum intersection.
- 21 mainnet validators; "≥100K TPS" is a target.

LS-08 reached the same view. `[READ lines 1–80, 255–300 + grep]`

---

## 3. The latency frontier, its lower bounds, and Byzantine + crash models

E's table has Alpenglow, Minimmit, Kudzu and Simplex. The result of 2026 is that **two-round commit is now tight in the hybrid f + c model, in both its forms**.

**Hydrangea: Optimistic Two-Round Partial Synchrony with Improved Fault Resilience.** Shrestha, Kate, Nayak. ePrint 2025/1112. Earlier title: "…with One-Third Fault Resilience", which is the version Alpenglow cites.
- **Protocol.** n = 3f + 2c + k + 1, k ≥ 0.
  - Commits in 2 rounds (one vote round, quorum n − p) when at most p = ⌊(c + k)/2⌋ parties are faulty of either kind.
  - Commits in 3 rounds under the full f Byzantine and c crashed.
  - Slow path: block certificate of ⌈(n + f + 1)/2⌉ votes, commit quorum 2f + c + 1, timeout certificates of n − f − c, a 3Δ view timer.
  - PKI, signed messages, static adversary, single leader.
- **Lower bound (Thm 2/3).** No authenticated, partially synchronous broadcast at n = 3f + 2c + k + 1 has a two-round optimistic commit tolerating more than ⌊(c + k + 2)/2⌋ faults. At c = 0 this is Kuznetsov–Tonkikh–Zhang's 3f + 2p − 1.
- **Critique of Alpenglow (§7).** Alpenglow's 20% + 20% optimistic claim "does not hold under partial synchrony and in fact contradicts our lower bound".
- **Measured.** At n = 100, failure-free: about 20% below Jolteon\* and 10% below its own slow-path-only variant. The fast path needs about 90% of votes, which often means waiting on far regions.
- `[READ ~14/20 pp: abstract, §1–3, §4 statement and proof set-up, §5.1–5.2, §6–7]`

**Orcaella: Recoverable Flexible Consensus.** Kokoris-Kogias, Sonnino. arXiv 2607.04789v3, 10 Dec 2026. Earlier versions were titled "Hybrid Fault Tolerance with Client-Selectable Finality Latency".
- **Lower bound (Thm 51, protocol-independent).** Every partially synchronous Byzantine broadcast under (f, c) with two-delay good case needs **n ≥ 5f + 3c − 1**. This is two rounds under the *full* budget, not an optimistic path, and it also closes n = 5f + 3c − 2 for even c, which Hydrangea leaves open.
- **Protocol (Thm 7, Alg. 1).** A two-round Simplex under hybrid faults that meets the bound.
  - At n = 5f + 3c − 1 the quorum is forced to n − f − c and the value-certificate threshold to 2f + c.
  - Live with f + c silent; no fallback path.
- **Client-selected finality.**
  - A 3-delay "Checkpoint" rule (one round of post-votes) is safe within an epoch up to n − 2f − 2c − 1 Byzantine.
  - A 4-delay "Resilient Path" (one witness round) makes every confirmation recoverable after a fork.
  - On a fork, replicas use only their own signed evidence to evict at least f + 1 provably Byzantine replicas and certify a unique restart. This needs synchronous recovery, and the paper proves the restart tolerates fewer faults under partial synchrony.
  - Example: n = 100, f = 10, c = 17 is live with 27 silent, and finalized logs survive 10 / 19 / 45 Byzantine after 2 / 3 / 4 delays.
- **What an abstract-only reader gets wrong.** The arXiv API still serves v1's abstract ("tight bound of n ≥ 5f + 3c + 1"). v3 says 5f + 3c − 1. Cite v3.
- No mechanization. A DAG variant (OrcDAG) is evaluated in App. F.
- `[READ ~10/40 pp: abstract, §1, Alg. 1 certificates, §4.1 Thm 7 with proof, Thm 51 statement and proof opening]`

**Hydrozoan / Optimal-Hydrozoan** (arXiv 2609.25918; §5 has the protocol). It restates Hydrangea as n = 3f + c + 2p + 1 with 2p ≥ c, moves it onto an uncertified DAG, and with Optimal-Hydrozoan meets Hydrangea's bound at n = 3f + c + 2p − 1, in Lean. At p = f + c, 3f + c + 2p − 1 = 5f + 3c − 1, exactly Orcaella's bound: **the optimistic and full-budget frontiers meet** `[INFERRED]`.

**The hybrid frontier, for pqois** `[READ the theorems named; rows marked INFERRED are our arithmetic]`:

| Committee | Best good case | Tight? | Source |
|---|---|---|---|
| n = 3f + 2c + 1 (pqois) | 3δ under the full f + c budget | yes, for every n ≤ 5f + 3c − 2 | Orcaella Thm 51 |
| same | 2δ when ≤ ⌊c/2⌋ faulty, else 3δ | one fault short | Hydrangea k = 0 `[INFERRED]` |
| same, c even | 2δ when ≤ c/2 + 1 faulty | tight | Optimal-Hydrozoan (DAG, unimplemented) + Hydrangea Thm 3 |
| n = 3f + 2c + k + 1 | 2δ when ≤ ⌊(c + k)/2⌋ faulty | gap of 1 | Hydrangea |
| n ≥ 5f + 3c − 1 | 2δ under the full budget, no fallback | tight | Orcaella Thms 7, 51 |
| signature-free, any of the above | nothing found | open | Floor-IT is c = 0 |

**Alpenglow v1.2 on "20 + 20"** (29 Jul 2026).
- **What is proven.**
  - Assumption 1 (Byzantine stake < 20%) gives safety and liveness (Thms 1–2).
  - Adding ≤ 20% crashed (Assumption 2) keeps safety.
  - Liveness then needs Assumption 3 ("Rotor non-equivocation": no two correct nodes reconstruct different blocks in a slot). Corollary 44 is only sketched.
  - Example 45 shows 18% Byzantine plus 20% crashed plus two latency clusters breaking Assumption 3.
- **Concession and counter.** v1.1 conceded the point, and v1.2 (§1.5) repeats the concession unchanged: it "needs Assumption 3 for fault rates higher than 20%". It counters that Hydrangea at an 80% one-round quorum gets f = 13%, 33% total, and calls Hydrangea leader-bandwidth-bound and "underspecified for practical implementation".
- **Reading.** The papers do not contradict each other. They price the same thing differently.
- **Mainnet.** Votor has replaced TowerBFT since epoch 1064 (2026-10-21). No primary measurement of mainnet finality was found `[SNIPPET; LS-02 §5.5]`.
- **For pqois.** Do not import 20 + 20 as a resilience claim. 3f + 2c + 1 is the partial-synchrony-correct form.
- `[READ v1.2 §1.2, §1.5, §3.3; v1.1 same]`

**Two-round protocols at 5f + 1, briefly.**
- **Kudzu** (Shoup, Sliwinski, Vonlanthen; arXiv 2505.08771, DISC 2025): n = 3f + 2p + 1, the c = 0 case of Hydrangea, threshold BLS. `[READ §1–2, §3.3.1]`
- **Minimmit v7** (Jan 2026): drops the slow path; admits Hydrangea has better crash resilience.
- **Multimmit** (Lewis-Pye, O'Grady, Clabby; arXiv 2607.21021v7, Nov 2026): n ≥ 5f + 1, multi-chain.
  - Payment receipts: n − f acknowledgments about 2δ after dissemination, final across committee changes (Thm 6).
  - Lower bound for *threshold prefix rules* (Thm 4): safe iff μ_rec ≥ f + 1 and μ_fin ≥ μ_rec + 2f, so 5f + 1 is needed. The authors say this concerns "these specified rules, not all protocols". Prop. 1: deleting Raptr's second round breaks consistency at any n.
  - Measured: 50 validators in 13 regions, 383 → 411 ms median from 0.1 M to 1 M tx/s. BLS throughout.
  - `[READ abstract, §1, §5.4, Thm 6]`
- **Hermes** (Ranchal-Pedrosa, Kang, Giridharan, Sadoghi, Malkhi, Marsh; arXiv 2607.25916v2, Jul 2026): n = 5f + 1, everyone proposes and casts one vote, with no nullify votes.
  - A timely honest leader finalizes in 2δ. Otherwise *any* n − f votes, matching or not, finalize the heaviest common prefix at 2Δ + δ.
  - Aims at the tail. No evaluation in v2 (the contribution list points at "Section ??"). Paper proofs.
  - For pqois: a share bound to (view, digest) does not fit prefix finality, since the finalized digest is not known at vote time `[INFERRED]`.
  - `[READ abstract, §1, Table 1, §2, lemma statements]`
- **Gatling** (Scaffino, Resnick, Neu; arXiv 2606.18220, Jun 2026): K staggered black-box instances of one roster, merged deterministically.
  - Security preserved (Thm 4.1); inter-proposal time T/K (Thm 4.2); good-case transaction latency (3 + ε/2)Δ; optimal K under head-of-line blocking from crashed leaders (Thm 5.1).
  - Measured on Simplex: 244 ms end-to-end, 50 ms slots.
  - The only formal result on merging several instances into one log. A sealed item in the merged log should not open before every earlier merged position is decided `[INFERRED]`.
  - `[READ abstract, §1, Table 1, Thms 4.1–4.2]`

**Fast Tendermint and its agreement violation.**
- **Fast Tendermint** (Vander Vos, Cason; arXiv 2608.13434v2, DISC 2026).
  - n > 5f. Prevote and precommit merge into one step and locked/valid state into one pair; decide on n − f precommits, so 2δ.
  - **For pqois.** The precommit is the only vote. A share on it with reconstruction threshold n − f yields a key only to a holder of a decision certificate: release iff decided, at 2δ, but only at 5f + 1 (5f + 3c − 1 hybrid) `[INFERRED]`.
  - `[READ abstract, §1–3 opening]`
- **Revisiting Fast Tendermint: an agreement violation and two repairs** (Ranchal-Pedrosa; arXiv 2610.16442v2, Nov 2026).
  - **The bug.** In FT-1 (August 2026), line 34 lets a validator advance on a quorum from a higher round, while line 32 records a 2f + 1 certificate only for the current round. A validator can therefore skip the round that holds the evidence of a decision.
  - **Consequences.** One Byzantine validator suffices. With a fault budget ≥ 2 it works with no same-round equivocation. The scripted Quint run is `double-round-skip.qnt`.
  - **Why the model missed it.** The August Quint model let timeouts fire only in the current round, so its safety result could not reach the pseudocode.
  - **Repairs.** "Patch" records the higher-round certificate before entering s + 1 (adopted in v2 and the DISC version); Lemma 4 bounds stragglers at f. "Walk" and "Justify" are alternatives. Justify carries k(n − f) signed precommits for k dead rounds: 810 at n = 101, f = 20, ten rounds. That is costly with post-quantum signatures.
  - **Proofs.** Safety with certificate exits holds at n ≥ 3f + 1 (Thm 15) and progress at 5f + 1 (Thm 16), by hand. Machine-checked FT-2 proofs exist elsewhere (§8).
  - `[READ abstract, §1–3.2, Thms 15–16, §8.1]`
- **SoK: Design Choices in Tendermint BFT** (Taheri-Boshrooyeh, Hassanzadeh-Nazarabadi; arXiv 2611.15847, Nov 2026).
  - Nothing on the new bounds.
  - CometBFT numbers: 128 validators in 16 AWS regions, about 2.5 s per block, of which about 1 s is the default commit timeout; crashing 42 of 128 cuts throughput from 438 to 164 tx/s.
  - It describes FairBlock's height-identity IBE through ABCI++ vote extensions: the height-only key the two-layer round key avoids.
  - `[READ abstract, performance subsection, FairBlock paragraph]`

**Other lower bounds** (all [ABSTRACT] or theorem-list reads):
- Attiya–Flam–Welch (PODC 2026, arXiv 2510.04310): no canonical-round randomized algorithm has bounded expected rounds for 3f < n ≤ 5f. Content-dependent "gather" escapes it, which is why 3f + 1 IT protocols need echo amplification and Quintus-Fixed at 5f + 1 does not.
- Efron (arXiv 2607.14413): Ω(t²/(n log n)) rounds against a full-information adaptive adversary, synchronous.
- Abraham–Nayak–Ren–Tas (ePrint 2026/639): a *synchronous* hybrid bound. No provable protocol with t Byzantine, c crash and a p-resilient two-round fast path exists for n ≤ 2t + 2p + c − 1; Δ-Sync Simplex reaches 2t + 2p + c + 1 with transferable 2δ certificates.

**What changed** `[INFERRED]`.
- **Good-case latency is closed.** Hermes calls it "essentially closed": signed or not, pure or hybrid, the thresholds are known and met.
- **The frontier moved** to the tail (Hermes), inter-proposal time (Gatling), quorum *location* (Hydrozoan: a round that must wait for a remote region costs about 1.7× one that does not, so three local rounds beat two remote ones), and what a fork beyond f costs (Orcaella).
- **For pqois:** three rounds at 3f + 2c + 1, plus Hydrangea/Hydrozoan's free ⌊c/2⌋ fast path. Two rounds under the full budget costs about 2f + c more members.

**Open.**
- A dual-path protocol decides on two vote types. A release share riding only the slow-path vote never opens at 2δ, and riding both needs two reconstruction thresholds (n − p and the slow quorum). No paper treats it `[INFERRED]`.
- No signature-free hybrid protocol exists, and no mechanized hybrid *leader-based* protocol.

---

## 4. Multiple concurrent proposers, inclusion and censorship resistance

E §4 has the mechanisms (Anza MCP, Cadence, Prefix Consensus, Quantum Cadence) and the only two sealed-proposal designs (Cadence's pairing IBE released at the slot deadline; Anza's packed secret sharing released after the block). New:

- **MCP SoK** (Marsh, Ranchal-Pedrosa, Resnick; ePrint 2026/2684), the parts E did not read.
  - **Hiding definition.** App. B.5 defines semantic content hiding as View_A^{<τ}(B0) ≈c View_A^{<τ}(B1). Every hiding claim must name the observer set, the cutoff τ, the assumptions and the leakage.
  - **Under that definition:**
    - Garimidi–Neu–Resnick hides only until inclusion is inevitable, and not from the proposer that first receives the transaction.
    - Cadence protects only against newly built proposals.
    - Selecting among already-eligible proposals stays reactive.
  - **Fallbacks compound.** With k = 5 proposers each failing with q = 0.1, about 41% of slots fall back, against 10% for one proposer.
  - `[READ §1, App. B.5–B.6, table notes: ~250/3,976 lines]`
- **BRAID** (Resnick) exists only as a Devcon 7 talk; the SoK lists it as LMD-GHOST-based with sealing and release unspecified. **Solana Supernova** exists only as a Breakpoint 2025 talk. `[SNIPPET; SoK Table 2]`
- **FOCIL** was declined for Hegotá (§2.2). Ethereum spent its 2026 censorship-resistance slot on post-quantum preparation.
- **Post-quantum + multiple proposers + hiding**: still none. Quantum Cadence "does not address hiding". Weighted batch threshold encryption (ePrint 2026/2053) is pairing-based. Anza's hash-based packed sharing (E §4.2) is still the only post-quantum hiding mechanism for multiple proposers. `[READ; 2 searches]`
- **Gatling** (§3) is the formal tool for merging K proposer streams of one roster.
- **Barnacle** (§5) is the adaptive leader count for DAGs.

**For pqois** `[INFERRED]`.
- The SoK's definition is the one to write sealing claims against: "hidden from whom, until τ".
- pqois's release-after-decision with the (round, digest) key gives τ = the final decision. That is later than every published MCP design except Anza's.
- That gap is still open in the literature, and it is a contribution pqois can claim if it closes it.

---

## 5. DAG-BFT successors

D1 §4 (`docs/prior-art/D1-lit-blocklace-grassroots-dag.md`) already gives one paragraph each on Starfish, Bluestreak, Mahi-Mahi, Shoal++, Sailfish, BBCA-Chain, HammerHead, Autobahn/Morpheus, BlueBottle, Dugong, Steelhead, Beluga, FinWhale, and the Qiu–Xiao–Shao liveness counterexample for Mysticeti. This section adds only what D1 lacks, then says what the line as a whole changed.

**What was broken and what was fixed (one place).**
- *Mysticeti liveness after GST.* Qiu, Xiao, Shao (IEEE S&P 2026; `~/paperbin/2026-qiu-xiao-shao-mechanized-safety-liveness-mysticeti-lido-dag-sp26`) build an infinite post-GST trace in which no leader commits, find the same bug in the Sui implementation, and give a fix with a Rocq proof. Starfish (ePrint 2025/567) says Cordial Miners Prop. 38 has the same gap ("assumes without proof that all honest parties synchronize after GST") and repairs both with push-pacemaker rules. `[READ via D1 §0 item 2, §4.2]`
- *Pull-based synchronisation.* Beluga (2511.15517) names the "pull induction attack" (latency up to 50×, throughput down 15×); Sui adopted its synchroniser. `[READ via D1 §4.2]`
- *Bounded memory.* **Lifefin** (Zhang, Yang, Sonnino, Loza, Kate; arXiv 2511.15936v4, 1 Dec 2026). Any DAG protocol whose optimistic path needs later-round vertices to commit earlier ones lets an adversary with only the standard f faults, acting before GST, cause "mempool explosions": vertices accumulate uncommitted until a finite implementation must stop creating them, and then the votes the leader needs never appear. Liveness proofs that assume unbounded memory do not see it. The fix is an ACS-based fallback that commits a bounded set of vertices and resumes; it is instantiated for Sailfish and Mysticeti with "comparable throughput" and small added latency. `[READ abstract, §1, §3.1–3.2, §5 opening; 6/18 pp]`
- *Omitted rules found by mechanisation.* Dugong App. C reports an omitted tie-breaking rule in BlueBottle's indirect commit and safety violations in Black Marlin and S-Minnow. `[READ via D1 §4.2]` The S-Minnow paper (Kuznetsov, Perion, Tucci-Piergiovanni, "Minimizing Commit Rules for DAG-based Atomic Broadcast", arXiv 2608.18029) is now marked **withdrawn** on arXiv: the PDF link returns a "Paper 2608.18029 withdrawn" page. `[RAN curl, 2026-12-21]` Its abstract claimed provably minimal commit rules for eventual synchrony and asynchrony. `[ABSTRACT]`

**New protocols since D1.**
- **Hydrozoan** (Yu, Kokoris-Kogias, Sonnino; arXiv 2609.25918, 22 Sep 2026). An uncertified DAG in the hybrid model with f Byzantine and c crashed validators, on n = 3f + c + 2p + 1, assuming 2p ≥ c so that n ≥ 3f + 2c + 1. A leader commits in **two** message delays if at most p validators are faulty (fast quorum n − p, read directly off the next round's edges) and in three otherwise. Both paths run on the same blocks, so there are no new message types and no view change, and there may be several leaders per round. A "graded indirect rule" reconciles validators that decide by different paths, with one inequality: q_fast + q_weak > n + f. *Optimal-Hydrozoan* treats an equivocating leader as a detected Byzantine validator and reaches n = 3f + c + 2p − 1, the lower bound of Shrestha et al. (Hydrangea). It is proved but not implemented. All safety and liveness lemmas of both protocols are machine-checked in Lean 4 on Mathlib, in the `lean-dag` repository. The authors wrote and audited only the definitions and statements (about 1,000 lines per protocol); Claude generated the proofs (a few thousand lines each) and the authors did not read them. Measured on a Mysticeti fork at n = 10 with one validator in Tokyo: 215 and 268 ms at 10k and 100k tx/s against Mysticeti's 271 and 322 ms. The paper's main empirical point is that *where* a quorum is matters more than how many rounds it takes: a round that must wait for a remote region costs about 1.7× one that does not, so three rounds that avoid the remote tail (289 ms) beat two rounds that need it (402–409 ms). `[READ abstract, §I–II, §VII, §VIII.E, App. C opening, AI acknowledgment; ~8/22 pp]`
- **Orcaella** (Kokoris-Kogias, Sonnino; arXiv 2607.04789v3, 10 Dec 2026), "Recoverable Flexible Consensus". A two-delay protocol on n ≥ 5f + 3c − 1 that stays live under the whole f + c budget **without** a fallback path. Clients choose their finality rule: confirming after 2, 3 or 4 delays, a client's log survives forks with up to f, 2f − 1 or 3f + c − 2 Byzantine replicas. When a fork happens, replicas recover *using only their own signed evidence*: they evict the provably Byzantine replicas and agree on a restart that keeps every finalised log, including those of clients now offline. That needs synchronous recovery, and the paper proves the restart must tolerate fewer faults under partial synchrony. At n = 100, f = 10, c = 17 it stays live in two delays with 27 silent replicas, and finalised logs survive 10, 19 and 45 Byzantine replicas after 2, 3 and 4 delays. Note the version drift: v1's abstract (6 Jul 2026) claimed a *tight* bound of n ≥ 5f + 3c + 1 for the two-delay commit, and v3 runs at 5f + 3c − 1. `[READ v3 abstract, §1 contributions, theorem list; v1 abstract via arXiv API; ~4/30 pp]`
- **Barnacle** (Danezis, De Angeli, Vitanov, Jovanovic; arXiv 2609.03978). An adaptive number of leaders per round for any uncertified-DAG base protocol meeting four axioms (Mysticeti, BlueBottle, a crash-fault base). Thm 1: safety holds for *any* deterministic update rule. Thm 2: liveness after GST. In a healthy network latency is 6–13% below single-leader; under degradation it matches single-leader and stays 35–56% below a fixed high leader count. `[READ abstract, §1 contributions, Thm 1–2 statements, Table 4 rows]`
- **Lemonshark** (Hu, Yan, Yang, Liu, Li; arXiv 2604.03974, Apr 2026). Asynchronous; Bullshark's dissemination and consensus, with reliable broadcast and a threshold-signature global coin. It gives transactions in *non-leader* blocks "early finality" of their **outcome** before the block is ordered. Each block in a round owns a shard of the key space, and conflicting writes from earlier rounds are ordered deterministically, so a node can compute a final result without knowing the final order. Five AWS regions against Bullshark: up to 65% lower latency fault-free, about 50% with one failed node, about 24% at the maximum tolerated failures, at about the same throughput. `[READ abstract, §1, §2 model, §4.3 definitions; ~5/14 pp]`
- **Angelfish** (Yu, Losa, Shrestha, Wang; arXiv 2509.15847). Moves between leader-based and DAG-based operation by letting a fraction of parties only vote instead of proposing vertices. Against Hydrangea it is "only 36% slower" when Hydrangea orders empty blocks, with lower latency than Sailfish-style DAGs. `[READ abstract, §1 claims]`
- **Seamless reconfiguration for DAG-BFT** (Hu, Jehl, Franke-Bergmann, Li; arXiv 2610.00896v4). Claims to be the first provably correct reconfiguration for an *asynchronous* DAG that neither pauses dissemination nor waits for an epoch boundary. Its "Dynamic DAG-structured Byzantine Broadcast" keeps the quorum thresholds and the coin consistent across configurations. `[READ abstract, §1 contributions]` (§7 covers reconfiguration.)
- **Nemo-Nemo** (Kerur, Tennage, Jovanovic, Malkhi; arXiv 2604.08914) is the crash-fault DAG: all replicas propose, two-hop commit, and late leader proposals are deferred instead of dropped. `[ABSTRACT]`

**What the line as a whole changed in 2026** `[INFERRED from the above and D1]`. The uncertified DAG, with one signed block per validator per round and votes as edges, won the engineering argument: Sui (Mysticeti, then Beluga's synchroniser), IOTA (Starfish) and the Mysten/IOTA research lines all build on it. The research then moved in three directions:
1. The **fault model**: hybrid (f, c) with a two-delay fast path (Hydrozoan, Orcaella, BlueBottle at 5f + 1).
2. **Composition**: Dugong's parameterised Decider reproduces eight published protocols, Steelhead runs partially synchronous and asynchronous rules on one DAG, Barnacle varies the leader count.
3. **Robustness gaps**: liveness after GST, pull attacks, bounded memory.

Two habits are new and worth copying. Protocols now ship with a Lean model on a shared repository (`lean-dag`: Dugong, Steelhead, Hydrozoan). Several also say plainly that the proofs are machine-generated and only the statements are human-audited. That is exactly the trust partition ember uses, and it makes statement review the whole game.

**Relevance to pqois.**
- An uncertified DAG needs one transferable signature per block and none for votes, which is the cheapest shape for large post-quantum signatures, and Bluestreak cuts block metadata to about 320 B without BLS (D1 §0 item 5).
- Hydrozoan's parameterisation contains pqois's roster: n = 3f + 2c + 1 is the case p = c/2 (c even), so with no extra members an instance commits in two delays whenever at most c/2 members are faulty, and in three under the full f + c budget; Optimal-Hydrozoan stretches that to c/2 + 1, which the Hydrangea bound says is the most possible (§3). Two delays with *all* c crashed needs p = c, i.e. n = 3f + 3c + 1. `[INFERRED from the thresholds]`
- Release-after-decision on a DAG must key on the *commit* of the leader whose causal history orders the item, not on block inclusion and not on Lemonshark-style early outcome finality. The outcome being final while the order is not is exactly where a release would leak early. `[INFERRED]`
- Orcaella's client-selectable finality fits pqois's participant-chosen trust (each relying party picks its rule). But release happens once, so the instance must fix one release rule in its descriptor. If clients wait for stronger rules than the release rule, the release can still happen on a branch that a fork later evicts. Orcaella's recovery keeps finalised logs; it cannot un-release a key. `[INFERRED]`

---

## 6. Accountability, forensics and slashing

F §4 has BFT Protocol Forensics (2010.06785). D1 §4.2 has BlueBottle: a synchronous guard layer that names at least f_c + 1 culprits within 13Δ and reconfigures. §1.3 above has ABC/ABC++.

**Accountable Liveness.** Lewis-Pye, Neu, Roughgarden, Zanolini. ePrint 2025/693, CCS 2025.
- **Model.** "x-partially-synchronous": a GST, and in every window of g(Δ′) periods at least a 1 − x fraction are Δ-synchronous.
- **Results.** Accountable liveness is possible if and only if x < 1/2 and f < n/2.
  - Thm 1: a modified Tendermint achieves it for n/3 < τ < n/2.
  - Thm 2: impossible for τ ≥ n/2, even under synchrony.
  - Thm 3: impossible for x ≥ 1/2, which includes plain partial synchrony.
  - Thms 4–5: tight identification counts for PBFT-style protocols at x = 1/3.
- **What the abstract hides.** The "certificate of guilt" is not self-incriminating.
  - Every node signs and broadcasts its whole transcript, a Θ(n²)-per-view cost the authors leave unoptimized.
  - Each node runs a blame function ψ, and accusations from more than n/2 nodes form the certificate.
  - That certificate is trustworthy only to a party who also trusts the timing model and f < n/2. Accountable safety, by contrast, convicts with two signed votes whatever f is.
- `[READ ~8/21 pp: §1.1–1.4, §2.1–2.3, Fig. 2, Alg. 1]`

**Vigil: Accountable Liveness against Selective Silence.** Cheng, Sun, Zhou, Zhou, Chen. arXiv 2609.18778, Sep 2026, preprint.
- **Lower bound (Thms 1–2).** Under link non-observability, a node silent toward at most f honest nodes is indistinguishable from honest, so the silence-identification threshold is at least f + 1. A one-shot, feedback-free repair costs Θ(n³) authenticators (Cor. 2).
- **Vigil.** A Tendermint variant with synchronous 16Δ views.
  - Every node signs a bitmap of the votes it received; challenge–response audits follow.
  - It majority-accuses any node silent toward more than τ_A honest peers, which is optimal at τ_A = f.
  - It names at least ⌈n/3⌉ culprits even beyond n/3 (Thm 7).
- **Doubts.** A single preprint; its core result needs synchronous views.
- `[READ ~5/20 pp]`

**Beyond Optimal Fault-Tolerance.** Lewis-Pye, Roughgarden. ePrint 2025/070, AFT 2025.
- **Setting.** An SMR protocol with consistency resilience ρ_C and liveness resilience ρ_L, where ρ_C + 2ρ_L = 1, that is accountable for (1 − ρ_L)-bounded adversaries.
- **Thm 6.1.** A generic wrapper keeps that resilience. If delays around an attack are bounded by Δ\* (days, not seconds), it recovers in O(f_a·Δ\*) and rolls back at most the last 2Δ\* of finalized transactions.
- **Violation counts.** It gives optimal counts of how many consistency violations an adversary of each size can force. With ρ_L = 1/3, a 5/9 adversary forces one but not two.
- **Thm 6.2.** Rollback is Ω(Δ\*); bounded rollback is impossible in pure partial synchrony.
- `[READ ~6/24 pp: abstract, §1–2, Thms 6.1–6.2]`

**Recover from Excessive Faults in Partially-Synchronous BFT SMR.** Gong, Camilo, Nayak, Lewis-Pye, Kate. ePrint 2025/083, USENIX Security 2025.
- **Repair.** A deterministic repair under "strong commit" (a supermajority extends the block) for f_a ≤ ⌊2n/3⌋.
- **Detection.** Complete and sound fault detection up to n − 2. Closed-box detection costs ×O(n) bits; open-box detection for Tendermint and HotStuff costs O(n³) additive.
- **Implementation.** HotStuff in Rust: −4.3% throughput at 30 replicas.
- **Correction to earlier work.** The Sheng et al. detector can implicate honest replicas for 2n/3 < f_a ≤ n − 2.
- `[READ ~4/25 pp]`

**Too Late to Slash: Coordinating a Risk-Free Equivocation Attack.** Chung, Liu-Zhang. arXiv 2609.30509, Sep 2026.
- **Setting.** A coalition at the "monopoly threshold": enough weight to finalize two conflicting blocks *and* to censor the slashing transactions.
- **Attack.**
  - Members enroll by signing only an intent, which is not slashing evidence.
  - Below the threshold they abort, leaving no evidence.
  - At or above it they equivocate and censor slashing until they have withdrawn.
- **Thm 3.3.** This is an ex post Nash equilibrium for any gain ε > 0.
- **Recourse.** The paper names social slashing (an outside enforcer) as the only effective one.
- **Context.** Hydrozoan §I: across Sui's 1,230 epochs the tallying rule never reached its slashing threshold and no equivocation has been publicly recorded.
- `[READ ~7/23 pp]`

**Slashable Secrecy for Witness Encryption over Ethereum Finality.** Yihsuan Wu. ePrint 2026/2273.
- **Attack.** Validators finalize a *private* fork that satisfies a witness-encryption release condition, decrypt, and never publish, so the evidence never surfaces.
- **Defence.** From an *extractable* witness KEM: any distinguishing advantage yields Ethereum double or surround votes against keys the adversary controlled.
- **Caveat.** This holds conditionally on an extraction interface that the paper says "no witness KEM is yet shown to meet". Nothing is instantiated.
- `[READ ~4/37 pp]`

**Briefly.**
- **Repeated Agreement is Cheap!** (ePrint 2025/826, PODC 2025) excludes *both* sides of conflicting accusations. Synchronous, n = 2t + 1, threshold signatures. `[READ §1, §3]`
- **Optimal Multilevel Slashing** (arXiv 2405.08135) is committee-based. `[ABSTRACT]`
- **Signatures with Post-Compromise Accountability** (ePrint 2026/1203) is Schnorr-based, so not post-quantum. `[READ abstract]`

**Forensic support for the new protocol families** `[INFERRED unless tagged]`:
- **Signature-free protocols** (Generic Simplex, Simple-IT, Forget-IT, Floor-IT, Quintus) give d = 0, so no judge can convict anyone, unless a ratifier is added (§1.3).
- **Minimmit-style at 5f + 1.**
  - Two same-view L-notarizations meet in at least 3f + 1 signers.
  - An L-notarization and a conflicting M-notarization meet in at least f + 1.
  - No published cross-view theorem. `[READ 2508.10862 §3 thresholds]`
- **Alpenglow and uncertified DAGs** still have no theorem stating a culprit count (F §4.2, D1 §5).
- **Orcaella** is the first protocol whose fork *recovery* is driven by in-protocol signed evidence and proved (§3).

| Guarantee | Proven | Model and caveats |
|---|---|---|
| Accountable safety | ≈ n/3 culprits, unconditional | classic |
| ABC compiler | n/3 culprits | any closed-box protocol, quadratic, strongly adaptive |
| ABC++ | λ/3 culprits | sampled by VRF, 1-delayed adaptive |
| Komatovic et al. compiler (§7) | 1 − 2ρ of stake | quasi-permissionless, partial synchrony |
| Majorum FFG layer (§7) | n/3 | Thm 5 |
| Liveness accountability | majority accusation | x < 1/2, f < n/2; selective silence identifiable only above f (Vigil) |
| Recovery | bounded rollback ≤ 2Δ\* | needs a Δ\* bound |
| Economic deterrence | none under self-enforcement at quorum size | Too Late to Slash |

None of these is mechanized, except that Shipwright verifies the Accountable Confirmer and Accountable Byzantine Consensus (§8).

**For pqois** `[INFERRED]`.
- **Release cannot be rolled back.** Beyond f, any recovering instance rolls back finalized decisions up to 2Δ\*, but items released on that branch stay open, and Thm 6.2 says the gap cannot be closed in partial synchrony. Each descriptor's succession and evidence rule must say what a release on a later-rolled-back branch means for its relying parties.
- **Two options for high-value items:** release only "strongly committed" blocks (Gong et al.), or delay release past a 2Δ\* recovery horizon.
- **Wu's private-fork attack** is exactly the beyond-threshold threat to release-after-decision. A coalition holding a quorum's worth of shares can open items on a private decision. Each share is bound to (round, digest), so a share for digest′ is equivocation evidence, but only if it surfaces. Whether opening can be made to *require* publishing the conflicting shares is open.
- **Enforcement.** Too Late to Slash supports pqois's stance (no stake; each relying party decides whom to credit). Receipts must convict on their own: same-round equivocation, signer-naming, k = 0. An instance's own succession rule cannot be the punishment path for a coalition at quorum size.
- **Liveness evidence** is a separate, weaker class: majority-signed, valid only under a timing assumption, and not transferable to someone who doubts that assumption. A member crashed within the budget c is honest but silent, so a liveness rule may blame silence only beyond what c already allows.

---

## 7. Dynamic availability, permissionless consensus, reconfiguration

**Majorum: Ebb-and-Flow Consensus with Dynamic Quorums.** D'Amato, Saltini, Tran, Vonlanthen, Zanolini. arXiv 2601.03862, Jan 2026. The 3SF line's successor.
- **Available layer.** TOB-SVD (majority quorums, up to 1/2 Byzantine) with its decide phase removed. It has two confirmation rules: κ-deep, and fast confirmation in the proposal slot when everyone is awake and more than 2n/3 vote.
- **Finality layer.** FFG votes piggybacked on the *single* vote per slot: justified in t + 1, finalized in t + 2.
- **Theorems.** Thm 1 reorg resilience; Thm 2 dynamic availability; Thm 5 accountable safety (at least n/3 slashable); Thms 6–7 liveness and monotonicity.
- **Model.** Partial synchrony with a global awake time, adaptive adversary, slots of 4Δ.
- **What the abstract hides.** It needs an *unpredictable* proposer election (§2.1), which means single secret leader election or a VRF; no post-quantum answer is given. Paper proofs.
- **For pqois.** Not applicable, since instances are not dynamically available. The one-vote-per-slot piggyback is the same idea as the release share on the finalize vote.
- `[READ ~4/25 pp]`

**Ethereum's position.** Devnets run 3SF-mini (§2.2). No primary EIP or spec chose 3SF, SSF or Minimmit in 2026. The 2026 decision was post-quantum Gasper versus post-quantum Orbit. An ethresear.ch post and a LambdaClass blog place Minimmit on the roadmap `[SNIPPET]`. 3SF's accountable safety was model-checked with Apalache, SMT and Alloy up to 7 checkpoints and 24 votes (arXiv 2501.07958, Jan 2025): bounded, not a proof `[SNIPPET]`.

**The sleepy-model cluster** (synchronous, honest-majority, outside pqois's model) `[ABSTRACT]`:
- **Efron–Neu–Ren–Tas** (ePrint 2025/1856 = arXiv 2510.06023): tight good-case latency with irrational thresholds. Two-round good-case broadcast if and only if at least 1/φ ≈ 0.618 of active parties are correct; one-round BA if and only if at least 1/√2.
- **Nieto–Efron–Neu–Ren** (ePrint 2026/1873): fully fluctuating participation from a PKI and a VRF.
- **Tang–Ye** (ePrint 2026/960): an Ω(N²L) lower bound.
- **Lam–Lu–Tang–Zhang** (ePrint 2026/2024): 2Δ at 1/5 corruption, adapting to 1/3.
- **Yandamuri et al.** (ePrint 2025/1003).

The VRF dependence keeps recurring.

**From Permissioned to Proof-of-Stake Consensus.** Komatovic, Lewis-Pye, Neu, Roughgarden, Tas. ePrint 2025/1139.
- **The compiler.** A closed-box, epoch-based compiler from any permissioned protocol to proof of stake, in the quasi-permissionless setting (staked correct processes are always active).
  - It preserves consistency, ℓ-liveness, optimistic responsiveness and message-complexity order.
  - Thm 12: it *adds* (1 − 2ρ)-accountability, because each epoch's log is signed by a quorum.
- **Mechanisms.**
  - "Quit-enhanced" inner protocols.
  - An epoch ends at the first finalized block containing epoch-ending transactions from a quorum.
  - Each validator waits ℓ + Δ locally before issuing its epoch-ending transaction.
- **What the abstract hides.** Long-range attacks are not handled ("key-erasure techniques can be employed").
- **For pqois** `[INFERRED]`. A ready template for an instance's *succession rule*: quit-enhance the inner Simplex or Tendermint, end the epoch on a quorum of epoch-ending transactions, and have the quorum sign the epoch log. That signed log is a signer-naming receipt that names culprits on conflict.
- `[READ ~9/46 pp]`

**Any Friend of Yours: Asynchronous Consensus with Unknown Participants from Local Trust.** Amores-Sesar, Kamp, Villacis. ePrint 2026/2937.
- **Model.** Each process declares quorums over the identities it knows. There is no global threshold, dealer or CRS, and no bound on Sybil identities. Unlike Stellar, no "intact set" fixpoint is needed: guarantees are graded by a process's depth.
- **Results.** Validated reliable broadcast, proxcensus, graded gather, VSS, an approximate common coin, binary agreement, agreement on a core set, and SMR, all asynchronous. Also an impossibility: two disjoint groups, each guaranteed to decide without hearing from the rest, rule out consensus.
- **What the abstract hides.**
  - Safety rests on a *global* quorum-consistency condition that no single process can check.
  - The VSS and coin use ElGamal and Pedersen commitments, so they are not post-quantum.
- **For pqois.** The closest theory to "membership is each instance's business; relying parties choose whom to credit" and to open problem (b). It shows a cross-instance layer is possible without a global set, at the price of depth-graded guarantees and a missing post-quantum coin `[INFERRED]`.
- `[READ ~5/54 pp]`

**Permissionless, briefly** `[ABSTRACT]`.
- Byzantine Broadcast with Unknown Participants (ePrint 2025/2133).
- Permissionless Consensus from a Common Random String (ePrint 2026/1179; DDH or LWE samplers plus fine-grained proofs of work).
- SMR Among Strangers (ePrint 2025/616, proof of work).

**On the Limits of Consensus under Dynamic Availability and Reconfiguration.** Nieto, Neu, Ren. ePrint 2025/1829.
- **Model.** Plain "DAR": no social checkpoints, no key evolution while asleep; lock-step synchrony, fully adaptive corruption.
- **Result.** Consensus is possible if and only if a *simulation-resistant honest majority* holds (Def. 3.4; Thms 3.5 and 3.9). Sufficiency is via forward-secure signing of the latest log at each epoch end.
- **Second model.** Departing members perform a one-time "sign-off" (Def. 4.1), which gives a cheap good case (Thm 4.6).
- **For pqois** `[INFERRED]`.
  - The synchronous theorem does not apply, but the two mechanisms do: succession should require sign-off by departing members, and key evolution at each epoch end.
  - pqois's per-round keys are already one-way and slot-indexed. If members *erase* past-round secrets, receipts become forward-secure votes and old rosters cannot rewrite history.
  - Erasure must be a written requirement in the descriptor.
- `[READ ~10/23 pp]`

**When Can Stateless Recovery Defeat Byzantine Quorum Safety?** Mallick, Chebolu. arXiv 2610.07759. F read §1–5; this adds §6–10.
- **Bounds.** Conflicting q-certificates overlap in between 2q − n and b + c members, where c counts recovered honest identities (Thm 5.1). At n = 3f + 1 with one recovery, the overlap is exactly the f Byzantine plus the recovered node (Cor. 5.5).
- **Prop. 8.1.** Durably record a vote *before* releasing its signature and never roll it back; then conflicting certificates cannot both exist. Cloning is outside the model.
- **For pqois.** The release share is a second signed output per vote, so "durable before release" must cover it too. An evidence rule that intersects signer sets will otherwise convict a recovered honest member `[INFERRED]`.
- `[READ ~7/9 pp]`
- The sequel, ePrint 2026/3395 ("Rollback Protection for Recovery Quorums"), is on WANTED.

**Seamless Reconfiguration for DAG BFT.** Hu, Jehl, Franke-Bergmann, Li, Berger. arXiv 2610.00896v4, Dec 2026.
- **Design.** Asynchronous DAG-Rider-style reconfiguration with no pause and no agreed switching round. Each block declares its configuration, any pending change, and the configurations it has enabled. Old members run both configurations for 4 rounds.
- **What the abstract hides.**
  - A *trusted reconfiguration dealer* issues configurations and deals two threshold keys each.
  - At most one process joins or leaves per step.
  - Each configuration's f bound must hold *forever*. That rules out long-range attacks by assumption.
- **Not adoptable.** The block-carries-its-configuration idea is the part to keep.
- `[READ ~5/60 pp]`

**Transient Quantum Resistance, with Application to Ethereum Consensus.** Anchuri, Campanelli, Gennaro. ePrint 2026/1660.
- **Design.** Fresh per-epoch BLS keys bound to a post-quantum identity, using a seed from a finalized checkpoint.
- **Cost.** 592–688 B of reveal data per validator per epoch.
- **Caveat.** It admits that historical slashing and delayed forks "need additional rules". Once an epoch key falls, old evidence is forgeable.
- `[ABSTRACT]`

---

## 8. Mechanized verification of consensus

**Summary.** In 2026 machine-checked BFT proofs became cheap. Agents write the proofs, and humans audit a separate layer of statements:
- `lean-dag` with Steelhead and Hydrozoan;
- `hvanz/consensus-proofs`;
- Veil.

Nearly every mechanization found something wrong in the paper it formalized, and the bottleneck is now whether the *statement* is right.

**`lean-dag` / Dugong** (Danezis, Kokoris-Kogias, Sonnino; arXiv 2611.27473; `github.com/gdanezis/lean-dag`, last push 2026-11-28).
- **Scope.** About 125k lines of Lean 4, 40k of them concrete executions. One parameterized Decider covers 12 configurations. Each is proved to implement atomic broadcast, in Sailfish's and Sui–Duan's literal definitions. Eight published commit rules are shown equivalent to Decider rows. Leader scheduling, checkpoints, crash recovery and responsive liveness compose.
- **Provenance.** "AI agents produced most of the proofs"; statements live in proof-free files reviewed by hand; three standard axioms only.
- **The model.** A `BlockRecord` is a finite reference-closed universe in which honest authors have at most one block per round. A `View` is a reference-closed subset. Safety holds "for any two views". There is *no network* in the safety model; Agreement is over an `AsyncPace` run structure, for "reliable" validators only.
- **What the abstract hides.**
  - The Rust code is not linked to the model.
  - The file `Scheme/Safety/Statement.lean` does not state agreement. The real statements are `TotalOrder` and `Agreement` in `AtomicBroadcast/Statement.lean`.
  - That file sets `attribute [local instance] noFaults`, so f = 0 at the instance level, with faults carried by the `honest` set and `Params.Tolerates` instead. This is documented, because hybrid committees do not fit the core's n ≥ 3f + 1 class. Reviewers should know it.
  - The README warns that whether statements capture their meaning "has only human-plus-LLM review behind it".
- **Mysticeti liveness.** It rests on clause P8: a correct validator never advances past a round without building in it. That is stronger than the Qiu–Xiao–Shao (QXS) fix and is "the point at which the liveness development is conditional on something that deployed code has been observed not to satisfy".
- **Bugs found.**
  - *Black Marlin* (DISC 2025): at n = 4, two correct validators output blocks of correct authors in opposite orders. The README says the repair "descends to a supported anchor, and no validator can run it".
  - *S-Minnow* (arXiv 2608.18029, since withdrawn): its "resolved" means "some vertex of the slot is in the causal past", not "decided".
  - *Odontoceti*: indirect commits depend on iteration order.
  - *Mahi-Mahi*: the 5-round count holds only for non-equivocating authors.
  - *FinWhale*: three proof errors.
  - *Async BlueBottle*: order-dependence, since repaired.
  - Barnacle: 7 findings; RedSnapper: 34.
  - All from the README; the papers themselves were not checked.
- **Hybrid-fault rows.** `Hybrid/` at n ≥ 5f_b + 3f_c + 1. Hydrozoan at 3f + 2c + k + 1. A Hybrid-Mysticeti row live "from n = 3f + 2c + 1". A checkpoint layer, `SigningFaults`, at 3f + 2c + f_a < n with quorum n − f − c, which is pqois's q, proved for one epoch only. Its checkpoint certificates carry signer sets and have a soundness theorem. That is the nearest mechanized object to a signer-naming certificate, but signatures are symbolic.
- `[READ DG §5, App. A, App. C; README; statement files AtomicBroadcast/Statement.lean, Common/BlockRecord.lean, Common/Validators.lean, Scheme/Model/Rule.lean]`

**Steelhead** (arXiv 2609.30163v2): about 21k lines.
- **Split.** About 7k lines of audited statements, 10k of AI proofs needing "no reading", and **3k of executable witnesses** that evaluate every definition on concrete DAGs "so that a definition admitting no instance fails the build". This is an explicit guard against vacuity.
- **What it is not.** "The model has no execution": five assumptions enter as hypotheses (production, partial synchrony as a reference condition, fair schedule, coin floor, spread round).
- `[READ App. C]`

**Hydrozoan** (§5). Lean on Mathlib. Liveness goes through the slow path only; the fast path is a "performance fact". Feng et al. independently ported it to Veil and proved their model equivalent to the Lean source's definition of valid configurations, a rare cross-tool statement check. `[READ §VII; 2612.22330 §7]`

**Mysticeti in Rocq** (Qiu, Xiao, Shao; IEEE S&P 2026; on LiDO-DAG, PLDI 2025).
- **What is proved.** Safety (Thm 1) and liveness of a *modified* Mysticeti: weak liveness after GST + Δ (Thm 3) and strong liveness after max(GST + Δ, GCT) (Thm 4). 6,271 Mysticeti-specific lines.
- **Counterexample.** At n = 3f + 1, f ≥ 3: processes that jump rounds without building in them leave at most f + 3 ≤ 2f certificates per round, so nothing ever commits.
- **Fix.** After a "global catch-up time" (GCT), a process jumping to round r must build in every skipped round r′ it has not already decided through r′ − 2.
- **Deployment.** They found Sui susceptible; no confirmation that the fix shipped. IOTA took a different fix (Starfish).
- `[READ abstract, §1–4, Thms 1–5, Alg. 4]`

**Tendermint, Fast Tendermint and Simplex: `circlefin/formal-tendermint` and `hvanz/consensus-proofs`** (H. Vanzetto; last push 2026-12-19).
- **Tendermint** (Algorithm 1 of "The latest gossip", one height).
  - A TLA+ refinement chain Voting ← Operational ← Byzantine ← PartialSync.
  - Agreement: `THEOREM AgreementInv == Spec => []Agreement`, 1,127 TLAPS obligations.
  - Termination: 12,892 obligations, about 6.5 h. `TerminationThm == Spec => (EveryHonestProposesAgain => ∀ p ∈ Honest : ◇(decision[p] ≠ nil))`, with weak fairness on honest, delivery and `Tick` actions; no `OMITTED` steps.
- **Tendermint findings.**
  - **The paper's Lemma 5 is false as stated.** A Byzantine prevote arriving late can complete a lower-round polka; TLC counterexample `…WithinRoundPhase2LockShiftCounterexample`.
  - The entry-spread argument needs a "late entry" conjunct.
  - Lemma 6 needs a round bound.
  - Three quorum facts are still `ASSUME`d, TLC-checked at f = 1.
- **Signed Chan–Pass Simplex.** TLAPS (1,360 obligations for safety, 4,892 for liveness) plus Lean 4 without Mathlib (6,713 lines, 306 theorems, 13 s check).
  - **The paper's Lemma 5, second claim, is false.** Timers fire at GST before the proposal arrives.
  - **Theorem 5 is false as stated**: n = 4, δ = 1, Δ = 10 gives about 20.08 against the paper's 18.5.
  - The TLA+ model has fewer runs than the paper: `Deliver` hands over all pending messages at once.
  - In Lean, safety holds on runs with no forgery; quorums satisfy 3|Q| ≥ 2n.
- **Fast Tendermint FT-2.** Lean and TLAPS `agreementThm`, `asyncAgreementThm`, `timedAgreementThm`, `terminationThm`, and **`termination_not_vacuous`**, a fair behavior that meets the liveness hypotheses.
- **Do not overclaim FT's own paper.** It says its proofs are "formalized in TLA+" and that its Quint spec is model-checked. In Circle's repository the FT Quint files are run with `quint run` (random simulation of 100–120 steps), and there is no TLAPS proof of FT there. The machine-checked FT-2 proofs are the `hvanz` ones. Circle realigned its model to the pseudocode on 20 Oct 2026 (PR 6).
- **Assessment.** These are the cleanest top-level statements in the survey: agreement over all reachable states of a paper-level spec with Byzantine voters, a table of discrepancies with the paper, and a non-vacuity witness. The proofs are AI-generated, as stated.
- `[READ the READMEs, agreement.md, termination.md; FT paper abstract and §1; Circle repository tree]`

**Shipwright** (Leung, Zeldovich, Kaashoek; arXiv 2507.14080, Jul 2025).
- **Scope.** Lean verification of *executable* implementations against composable specifications. The environment is partially synchronous, drops and reorders messages, and has loosely synchronized clocks and arbitrary Byzantine messages.
- **Signatures.** Modelled as **raw bytes**: not assumed deterministic, and an adversary may produce other valid signatures on the same message.
- **Results.** The first PBFT implementation verified for both safety and liveness (views, view change, checkpointing, retransmission). Also Provable Broadcast, Locked Broadcast, the Accountable Confirmer and Accountable Byzantine Consensus.
- **Bugs found.** In its own PBFT, a new-view message with signatures from the wrong view. In prior work, **Bythos (CCS 2024) assumes deterministic signatures but links a randomized DSA, "allowing an adversary to … forge a quorum certificate".**
- **Trusted base.** A runtime of 1,836 lines of C plus ed25519-donna and OpenSSL.
- `[READ abstract, §2, §6.1, §7.1–7.4]`

**Veil multi-modal verification** (Feng, Zhao, Kafle, Pîrlea, …, Sergey; arXiv 2612.22330, Dec 2026).
- **Approach.** Agentic invariant inference in Lean.
- **Results.**
  - 92 of 92 non-violating TLAPS-Bench tasks.
  - Three new violations, confirmed by their authors: ZooKeeper safety, PirateShip safety, etcd Raft liveness.
  - Safety for 9 of 11 BFT models: Ben-Or, Tendermint, HotStuff, DAG-Rider, Bullshark, Cordial Miners, Mysticeti, Dugong, Hydrozoan.
  - **Violations in the published TLA+ models of PBFT (44 steps) and Tenderbake (26 steps).** These are model bugs; the protocols themselves were unaffected.
- `[READ abstract, §1, §7, Tab. 4]`

**Signature-free.** The only mechanized signature-free BFT component is Sailfish++'s optimistic reliable broadcast.
- Ivy over abstract quorums, plus Isabelle/HOL for the cardinality facts.
- Sailfish++ itself is TLC-only.
- Its "liveness" is a property of quiescent states, not a temporal theorem.

Generic Simplex (2609.32985), Simple-IT, UAC, Forget-IT, Floor-IT and Quintus have no mechanization: a grep found no relevant hits for Isabelle, TLA+, Ivy, Lean, Rocq, Quint or "mechanized". **A Lean or Isabelle proof of Generic Simplex with 1/3-VA would still be the first.** `[READ 2505.02761 §1, App. G.1.2]`

**Narrow or weak items, so they are not over-read.**
- The SoK on formal verification of consensus (arXiv 2608.21935) covers about 20 mostly pre-2025 developments and misses LiDO-DAG, QXS, `lean-dag`, Bythos and Shipwright.
- IsabeLLM's "consensus" theorem is `take k p = take k p'` for two chains of *one shared state*. There is no adversary, so it is irrelevant to BFT.
- Alpenglow has only community TLA+ and TLC models on 4–16 nodes.
- Algorand in CADP (2508.19452) and ACL2 dynamic-stake non-forking (2504.16853) are bounded or safety-only.

**What nobody has mechanized.**
- Signature-free Generic Simplex.
- Crash-plus-Byzantine thresholds in a *leader-based* Simplex or Tendermint.
- Reconfiguration of either.
- A Sheng-style "f + 1 culprits from two conflicting certificates" theorem for Tendermint or Simplex.
- Post-quantum or malleable signature semantics inside a consensus proof (Shipwright comes closest).
- **Release after decision**, apart from pqois's own Isabelle Tendermint model.

**For pqois** `[INFERRED]`.
- **Compare the Isabelle Tendermint release model clause by clause** with the Circle and `hvanz` refinement chain. Check especially:
  - the Lemma 5 and late-entry repairs;
  - the `EveryHonestProposesAgain` premise;
  - **the Fast Tendermint round-skip path**: does the model allow every timeout the pseudocode allows?
- **Use the `hvanz` Lean Simplex as the template** for the planned Simplex instantiation. It is signed Chan–Pass, f < n/3 with no c, and has no release share.
- **State the view-advance rule as a protocol clause** (the QXS and P8 lesson).
- **Model signatures as Shipwright does**: count distinct *signers*, never distinct signatures (the Bythos lesson). This matters more for post-quantum signatures, which are randomized.
- **Adopt Steelhead's executable witnesses and a `…_not_vacuous` theorem** for every liveness premise.

---

## 9. Other notable results

- **The Carnot Bound: Limits and Possibilities for Bandwidth-Efficient Consensus.** Lewis-Pye, O'Grady. arXiv 2603.11797, Thm 8.1.
  - Any protocol with two-round finality needs erasure-coding expansion of at least n/(n − 2f − f\*), about 2.5 at 5f + 1.
  - The proof uses only indistinguishability, so it covers signature-free protocols.
  - Three-round finality can get to about 1.33–1.5.
  - For pqois: another price on two rounds, paid in bandwidth `[READ abstract, Thm 8.1]`.
- **Asynchronous BA at lower cost, post-quantum status** `[READ abstracts and model sections of each]`:
  - **Hash-only MVBA/ACS** (Feng–Lu–Tang, ePrint 2024/1710, rev. June 2026): Õ(n²) at f < n/3, strongly adaptive. Footnote 3: "we assume a common coin, and omit its cost".
  - **Hash-only coins.** HashRand; Mizrahi–Wattenhofer (PODC 2026 brief announcement, arXiv 2603.02071): Õ(n^{7/3}κ) at (1/3 − ε)n with constant success probability, or Õ(n^{2.5}) perfectly secure at (1/4 − ε)n. Both fall below n > 3f by εn.
  - **Hash-only ACS with the coin included** (Das et al., ePrint 2024/677): O(κn³), static adversary.
  - **Multi-valued to one binary agreement**: ABEL (ePrint 2025/1488, perfect security); OciorACOOL (arXiv 2511.00263).
  - **Not post-quantum as stated**:
    - Feng–Mai–Tang (2026/998): discrete log.
    - Bacho et al. (2026/2627): BLS.
    - Circular Dragon (2026/2534): elliptic-curve DKG.
    - Dufay–Paramonov–Wattenhofer (2608.17552): threshold signatures plus an accumulator; Õ(n²κ) at t = Θ(n).
    - Ocior (2509.01118): BLS; single author, large claims.
  - **Post-quantum only with a post-quantum signature**: Dufay–Wattenhofer (2611.06479), synchronous, t < n/2, O(κ^1.303 n^2.303) bits. Its cost grows with signature size.
  - **Net**: no post-quantum, signature-free, Õ(n²) asynchronous BA with the coin included at n > 3f exists.
- **Lifefin's bounded-memory attack** (§5) and **Beluga's pull attack** (D1) are the 2025–2026 reminders that liveness proofs with unbounded buffers and pull-based sync do not describe deployed systems.

---

## 10. What this means for pqois v2, in one place

All `[INFERRED]`, from the sections cited. Ordered by how much it should change the design.

1. **Release cannot be undone, and recovery rolls back** (§6). Beyond f, recovery rolls back up to 2Δ\* of finality (Lewis-Pye–Roughgarden Thm 6.2), and a coalition can release on a private fork (Wu). Each instance descriptor must state what a release on a rolled-back branch means. High-value items can release only on strong commit, or after a recovery horizon.
2. **Run signature-free inside, add one signed CONFIRM per height** (§1.3). That one message is the receipt, the forensic evidence (f + 1 culprits at 3f + 2c + 1) and the release carrier. This is the ABC ratifier, which already has a published theorem.
   - The blocker: no signature-free protocol exists at n ≥ 3f + 2c + 1. Either write one (Generic Simplex 1/3-VA with crash-aware thresholds is the obvious candidate and an open research item), or pay n ≥ 3(f + c) + 1, or keep signed votes.
3. **The instance core at n = 3f + 2c + 1 is three rounds; a ⌊c/2⌋-fault two-round fast path is free** (§3, Hydrangea / Hydrozoan). Two rounds under the full budget needs 5f + 3c − 1 members (Orcaella). A fast path makes the release share ride one of two vote types. Choose one release threshold explicitly; the literature does not treat this.
4. **The release binding has a theorem behind it** (§2.5, Lie–Marsh Thm 3). Everything a release share can open must be fixed by the final decision before the share is disclosed. Lemma 1 is the template for a QROM version of PAPER's release bound.
5. **Check the Isabelle Tendermint model against the 2026 Tendermint mechanizations** (§8): Lemma 5, late entry, timeouts in non-current rounds. Fast Tendermint's agreement violation lived exactly in the gap between model and pseudocode. Model signatures as bytes and count signers.
6. **Certificates.** Signer-naming aggregates exist: Dovetail (106–117 kB, flat batch over many instances) and leanVM (recursive). Both name every signer, and both have classical-ROM proofs only (§2.2–2.3). SIMD-0772 shows the plain-list form on a production chain, with a two-epoch threshold rule that suits roster handover.
7. **Succession rule** (§7). The Komatovic et al. compiler (quit-enhanced inner protocol, epoch ended by a quorum of epoch-ending transactions, a quorum-signed epoch log) plus Nieto–Neu–Ren's sign-off on exit and key evolution or erasure. Erasure of past-round secrets must be a written requirement. Votes *and* release shares must be durable before they are sent (Mallick–Chebolu).
8. **Evidence rules** (§6). Safety evidence must convict on its own, because only outside enforcers count (Too Late to Slash). Liveness evidence is a weaker, conditional class, and must not blame silence within the crash budget c.
9. **Sealing claims** should be written against the MCP SoK's definition (§4): "hidden from whom, until τ". Post-quantum + multiple proposers + sealing until decision is still unclaimed in the literature.
10. **Participant-chosen trust** (§7). "Any Friend of Yours" is the strongest 2026 theory for consensus over locally declared quorums. Its missing post-quantum coin and its global consistency condition are the price.

---

## 11. The ten papers ember should read first

1. **Orcaella v3, Kokoris-Kogias and Sonnino** (arXiv 2607.04789v3, Dec 2026), Thm 7 and Thm 51. The exact, tight price of two-round commit under f Byzantine plus c crashed. Fork recovery from signed in-protocol evidence. Client-chosen finality rules.
2. **Hydrangea, Shrestha, Kate and Nayak** (ePrint 2025/1112), §4–§5 and §7. A two-round fast path at pqois's own n = 3f + 2c + 1, the hybrid lower bound that matches it, and the critique that makes Alpenglow's 20 + 20 a network assumption.
3. **Floor-IT, Abraham, Efron, Komatovic and Ranchal-Pedrosa** (ePrint 2026/1496). Signature-free reaches the signed optimum: 2δ at 5f − 1, refuting a 2021 conjecture. Read it with the 2Δ view-pacing catch in §1.1.
4. **Forget-IT, Abraham, Das, Efron and Komatovic** (ePrint 2026/355), with UAC (arXiv 2611.41761) as the simpler proof. 3δ IT BFT at 3f + 1 with O(1) storage. The view-length table in §1.1 starts from it.
5. **ABC++, Civit et al.** (ePrint 2025/1277), §4, unsampled. A closed-box signed ratifier gives forensics to any agreement protocol, which answers the open forensics row for a MAC-only core and fits a release share.
6. **Beyond Optimal Fault-Tolerance, Lewis-Pye and Roughgarden** (ePrint 2025/070). Rollback after excessive faults is unavoidable and Ω(Δ\*). Release-after-decision is the one step that cannot roll back.
7. **Finality Before Disclosure for Ledger Authenticators in the QROM, Lie and Marsh** (arXiv 2608.18605). The formal reason a release credential must bind the digest, and a QROM lemma about finality cuts.
8. **Hydrozoan, Yu, Kokoris-Kogias and Sonnino** (arXiv 2609.25918), with the `lean-dag` README. A DAG at 3f + c + 2p + 1 that matches the lower bound, with Lean proofs under the trust split ember uses (humans write the statements, machines the proofs), and the evidence that quorum location beats round count.
9. **Revisiting Fast Tendermint, Ranchal-Pedrosa** (arXiv 2610.16442), with `hvanz/consensus-proofs` (`tendermint/tla/termination.md`). How a model-checked Tendermint variant broke agreement through a model narrower than its pseudocode, and the mechanized Tendermint and Simplex proofs that corrected the papers' own lemmas. It bears directly on PAPER's Isabelle model.
10. **Any Friend of Yours, Amores-Sesar, Kamp and Villacis** (ePrint 2026/2937). Asynchronous consensus where each participant declares its own quorums, with no global set and no Sybil bound. The nearest theory to pqois's anti-totalizing, participant-chosen trust.

Close runners-up:
- Too Late to Slash (arXiv 2609.30509);
- From Permissioned to Proof-of-Stake Consensus (ePrint 2025/1139);
- the leanVM formal statement's "what is not proved" (§2.2);
- SIMD-0772 (§2.1);
- Quintus (ePrint 2026/1520), the simplest IT BFT to model.

---

## 12. What was not read; files; searches

**Not read** (consolidated from the six lanes):
- **Proof appendices.** Floor-IT §4, Forget-IT App. A, UAC App. B, Quintus-Responsive, Orcaella, Hydrangea, the Fast Tendermint repairs, Dovetail §3.5–3.7 and appendices, 2026/479 Thm 13's proof, the leanVM spec §4–9, the finality-before-disclosure appendices, Accountable Liveness §3–6, Vigil §5–9, ABC++ §5, Majorum, 2025/1139 §2–4, 2026/2937 §3–11, 2025/1829 §3.3.
- **Repository internals.**
  - `lean-dag`: the statement files of the Hybrid, Hydrozoan and Checkpoint arcs (README only).
  - `hvanz`: the Lean sources (READMEs only).
  - The Commonware Quint files.
  - The QXS Rocq artifact.
  - Bythos beyond Shipwright's citation.
- **Abstract or snippet only.**
  - Fast TetraBFT (beyond §1), Aspen, Cassandra.
  - "Reaching Univalency with Subquadratic Communication" (Lewis-Pye, arXiv 2602.05356).
  - The amortized asynchronous RBC (2605.10372), dishonest-majority broadcast (2612.01626), lattice agreement (2611.27663).
  - Hydrangea++ (supra.com PDF, not fetched).
  - The "Two-round Simplex 5f − 1" and "Fast Simplex FVS" blogs.
  - "Accountable Safety Implies Finality".
  - GALUPA.
  - The SoK "Speedy Secure Finality" (2512.20715).
  - Nemo-Nemo; Flamingo; Pangolin; the two DAG-MEV papers (2609.20069, 2607.13378).
  - The 17 Dec Ethereum consensus-layer call outcome (known only via ethereum.org).
  - SIMD-0772's 49 inline review comments and the third-party Lean proofs linked there.
  - Alpenglow mainnet finality: no primary measurement found.
  - Whether Sui shipped the QXS fix: not found.

**Added to `~/paperbin/`** this survey (each `.pdf` with a `pdftotext -layout` `.txt`, unless noted):
- `2026-yu-kokoriskogias-sonnino-hydrozoan-dag-mixed-byzantine-crash-2609.25918`
- `2026-hu-yan-yang-liu-li-lemonshark-async-dag-bft-early-finality-2604.03974`
- `2026-danezis-deangeli-vitanov-jovanovic-barnacle-adaptive-multi-leader-dag-2609.03978`
- `2026-hu-jehl-frankebergmann-li-seamless-reconfiguration-dag-bft-2610.00896`
- `2025-yu-losa-shrestha-wang-angelfish-leader-dag-anywhere-between-2509.15847`
- `2026-kokoris-kogias-sonnino-orcaella-recoverable-flexible-consensus-2607.04789`
- `2026-bondarev-ziborov-yanovich-sok-formal-verification-consensus-protocols-2608.21935`
- `2026-feng-zhao-kafle-pirlea-sergey-multimodal-verification-distributed-protocols-veil-2612.22330`
- `2025-leung-zeldovich-kaashoek-shipwright-liveness-byzantine-lean-pbft-2507.14080`
- `2026-li-sekar-simd-0772-post-quantum-consensus-safety-pr772-b2008b0.md` (markdown)
- `2026-leanethereum-leanvm-readme-fetched-2026-12-21.md` (markdown)
- `2026-polyanskii-vantage-availability-graded-broadcast-signature-free-bft-2608.16504`
- `2026-polianskii-optimistic-reliable-broadcast-three-steps-2610.05445`
- `2026-fernandez-pinto-bravo-chockler-gotsman-fast-tetrabft-2606.03754`
- `2026-attiya-flam-welch-canonical-rounds-fail-optimal-byzantine-resilience-2510.04310`
- `2026-lewis-pye-ogrady-carnot-bound-bandwidth-efficient-consensus-2603.11797`
- `2026-dufay-paramonov-wattenhofer-optimal-adaptive-multivalued-ba-2608.17552`
- `2025-chen-cool-optimal-error-free-asynchronous-ba-2511.00263`
- `2026-damato-saltini-tran-vonlanthen-zanolini-majorum-ebb-and-flow-dynamic-quorums-2601.03862`
- `2026-chung-liuzhang-too-late-to-slash-risk-free-equivocation-2609.30509`

ePrint papers used were read from the local mirror: 2024/677, 1710; 2025/070, 083, 826, 1112, 1139, 1277, 1829; 2026/355, 479, 639, 998, 1496, 1520, 1660, 2273, 2627, 2684, 2937.

**Appended to the consensus-release WANTED list:**
- ePrint 2026/3395 (Kusuma, "Rollback Protection for Recovery Quorums")
- ePrint 2026/3288 (Morais, "Validator Changes and Equivocation Tolerance for Payments")

Both are past the mirror; only their titles were seen.

**Searches.** Kagi returned HTTP 429 throughout. We used:
- the arXiv API (a 120-entry cs.DC census for "Byzantine" with consensus, agreement or broadcast, plus about twenty topical queries, until it too returned 429);
- arXiv abs pages;
- a regex search over the ePrint mirror's local catalogue;
- about fifteen WebSearch queries;
- GitHub API and raw fetches (the SIMD repository, EIPs, the `lean-dag`, `circlefin/formal-tendermint` and `hvanz/consensus-proofs` READMEs and statement files);
- the IT-Kuplex blog;
- ethereum.org.

No query contained names or paths.
