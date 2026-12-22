# L23 sub-lane E: multiple concurrent proposers, Simplex-family and signature-free consensus (2025 to 2026)

Tags: `[READ]` = I read it in the cited paper section, theorem or line; `[READ, snippet]` = search result or README text only; `[RAN]` = command and output; `[INFERRED]` = my own reasoning or arithmetic. Paper texts I used are in `E-work/dl/` (my fetches) and in the sibling directories named below. "L16", "L10", "L19", "L12" are the sibling reports under `consensus-release/`.

Sources read in full (main text and the appendices that carry the theorems):
- arXiv 2609.32985v1, Losa, Wang, Xiang, Yu, "Simple and Fast Signature-Free Blockchain Consensus" (26 Sep 2026). All 57 pages.
- arXiv 2606.14404v2, Yu, Villacis, Losa, Xiang, Wang, "Simple-IT" (29 Oct 2026). All.
- arXiv 2610.32803v1, Jalalzai, Klenze, Komatovic, "Quantum Cadence" (23 Oct 2026). §1 to §8 and the lemma statements; not the proofs in App. A and B.
- arXiv 2607.02275v2, Babel et al., "Cadence" (7 Jul 2026). §1 to §9, App. A.3, App. C.1 to C.2, theorem statements of C and D.
- arXiv 2509.23984, Garimidi, Neu, Resnick, "Multiple Concurrent Proposers: Why and How". §1.2, §2.1.3, §2.2 to §5.
- arXiv 2602.02892v2, Xiang, Tonkikh, Spiegelman, "Prefix Consensus" (16 Jul 2026). §1 to §9, Thm A.14, A.15, B.4 to B.7, App. B.1, C.1 to C.2.
- Alpenglow white paper v1.2 (29 Jul 2026): §1.1 to §1.3, §1.5, §1.6, §2.2 to §2.6 (part), Thm 1 and 2, §3.3, all of §5 (Quantumglow), §6.3 to §6.5.
- arXiv 2607.17700, Kniep, Sliwinski, Wattenhofer, "Distributed Quorum Signatures" (DQS). All.
- arXiv 2611.10403v3, Ioffe, Malkhi, "QUASI". §1, §2 (part), Thm 1 and 2, §6.1, Table 2, §7 (consensus part), §8.
- ePrint 2026/2684, Marsh, Ranchal-Pedrosa, Resnick, "SoK: Multiple Concurrent Proposer Blockchains": §3, §5, §6, Tables 2, 3, 12 to 15.

Read in part (abstract, introduction, main theorem, evaluation): Mysticeti (arXiv 2310.14821v6), Minimmit (2508.10862v7), Sailfish++ / optimistic RBC (2505.02761v5), Forget-IT (ePrint 2026/355), Quintus (ePrint 2026/1520), Simplex (ePrint 2023/463), "Optimal Signature-Free Consensus Made Simple" (arXiv 2611.41761, 30 Nov 2026), SILMARILS-MV (arXiv 2610.31814, 22 Oct 2026). Abstract only: Kudzu, Gatling, Multimmit, Hermes, "Domain Specific Post Quantum Signatures" (2609.24689).

---

## 0. Cold question

> "For a post-quantum chain where signatures are large or slow, which of these protocols minimise transferable-signature and certificate use, what are their proven resilience and latency and their measured numbers, and how does each handle multiple concurrent proposers and sealed proposals?"

**Zero transferable signatures, safety and liveness from authenticated channels (MACs) and hashing only:**
- Generic Simplex with 1/3-VA: n ≥ 3f+1, eventual synchrony, commit 3δ, block time 2δ, O(n²) messages per view (at most 13·n·(n−1)), view timeout 7Δ (6Δ with the strongly unanimous variant). With Fast VA: n ≥ 5f+1, commit 2δ, timeout 4Δ. One leader per view, no multiple proposers, no hiding, no evaluation. [READ 2609.32985 Table 1, Thm B.4, B.5, B.14, B.15, B.17, C.1, C.9, E.1]
- Simple-IT: n > 3f, commit 4δ with Bracha RBC, or 5δ worst and 3δ optimistic (at most ⌊n/2⌋−f faults and correct previous leaders) with Opt-RBC. Measured: 50 nodes in 5 GCP regions, 170,000 tx/s at about 0.7 s (mempool variant), 120,000 tx/s (dispersed variant) with at most 10% more latency than BLS DispersedSimplex; the same DispersedSimplex with ML-DSA-65 has about twice the latency. One leader, no hiding. [READ 2606.14404 Tables 1 to 3, §5]
- Quantum Cadence (Quantum Chorus + Coda): n = 3f+1, partial synchrony plus synchronized clocks, **multiple concurrent proposers**, fast path = dissemination plus two vote rounds (finality by D+2δ), no certificate in any message. Signatures only for accountability: at most 2 per validator per slot whatever the number of proposers, 1 per proposer. Simulated: 200 validators, 20 proposers, about 200 ms to finality, about 150 ms to speculative finality; 5,000-byte signatures add at most 16 ms. **It does not hide proposals** ("this paper does not address hiding"), and its slot scheduler is only outlined. [READ 2610.32803 abstract, §3, §4.1, Lemma 6, §6, §7]
- Sailfish++ (signature-free DAG): leader vertex 3δ optimistic, average 5.6δ, O(n³) bits per view. [READ 2606.14404 Table 2 and fn. 1; 2505.02761 abstract]

**One-time hash signatures, no aggregate, no certificate messages:** Quantumglow (Alpenglow v1.2 §5). Under 20% Byzantine plus 20% crashed stake, one-round finality at 80% and two-round at 60%. Three signatures per validator per slot in the common case (two 952-byte WOTS signatures and one 24-byte preimage). 129 Mbit/s of vote traffic per node at n = 1,500 against 63.8 Mbit/s with BLS; simulated median finalization 140 ms against 130 ms. One leader per slot; hiding not addressed. [READ v1.2 §5.2, §5.4, §6.4, Table 24; DQS §6, Fig. 7]

**One signature per block, no certificates, but every block must be transferable:** Mysticeti (uncertified DAG). n = 3f+1, 3 message delays, 106 validators on Sui at 400 ms p50, over 200,000 tx/s at 0.5 s on a WAN. All validators propose every round, but inclusion is only eventual and nothing is hidden. [READ 2310.14821 abstract, §I, §II.A; SoK Table 3, Table 15]

**Signature-heavy, poor fit for large signatures:** Cadence/Chorus (BLS aggregate certificates per proposer, pairing IBE for hiding), the Anza MCP gadget (every consensus block embeds relay attestations that each embed proposer signatures), Prefix Consensus (nested quorum certificates; the optimised version has each party sign every coordinate with threshold BLS). [READ 2607.02275 §4.1 to §4.3, C.2; 2509.23984 §3.2.3 to §3.2.5; 2602.02892 §3.1, C.1 to C.2]

**Sealed proposals exist in exactly two of these protocols, and both are pre-quantum or low-resilience:**
- Cadence: threshold IBE to the slot identity, f+1 of 3f+1, share released **at the slot deadline with the first-round vote**, before anything is decided. Hiding there means only "too late to submit a reactive proposal". [READ 2607.02275 §4.2, §7.2, App. A.3 item 3, C.2]
- Anza MCP: packed secret sharing of each batch to relays (hash-only, no keys), released by each relay **after** the underlying consensus outputs the block; hiding until the batch is in the protocol's valency. Needs f < n/5 and three timed phases (T_s−2Δ, T_s−Δ, T_s). [READ 2509.23984 Def. 11, §3.2, §4.1, Thm 4]

No paper I found combines post-quantum consensus, multiple proposers and proposals sealed until consensus. Quantum Cadence is the nearest and leaves hiding out. [READ; one Kagi query on exactly this returned Quantum Cadence, Cadence and the Anza paper only]

---

## 1. Table: one row per protocol (question 1)

δ = actual delay, Δ = known bound. "Sigs" counts public-key signatures a validator creates per block or slot in the good case; verification is about n times that unless noted. "Cert" = is there a compact transferable proof of finality.

| Protocol | Model | Resilience | Good-case commit | Faulty leader / fallback | Messages, bits | Sigs created per validator per block | Compact transferable finality cert |
|---|---|---|---|---|---|---|---|
| **Generic Simplex + 1/3-VA** | eventual synchrony, authenticated channels, static adversary | n ≥ 3f+1 | ℓg = 3δ; block time 2δ; steady state 3δ; eventual worst case 5δ | view timeout ≥ 7Δ (6Δ strongly unanimous); k-gap 4δ + k(Δto+3δ) | ≤ 13n(n−1) messages per view; O(n²(L+κ)) bits | **0** | **None.** Nothing is transferable |
| **Generic Simplex + Fast VA** | same | n ≥ 5f+1 | 2δ; block time 2δ; worst 3δ | timeout ≥ 4Δ; k-gap 3δ + k(Δto+3δ) | O(n²) messages | **0** | None |
| Generic Simplex, synchronous 1/4-VA | synchrony | n ≥ 4f+1 | 2δ | fallback 3Δ+2δ per faulty view; **consistency depends on timing** | O(n²) | 0 | None |
| **Simple-IT** (Bracha / Opt-RBC) | eventual synchrony, authenticated channels | n > 3f | 4δ / 5δ, optimistic 3δ with ≤ ⌊n/2⌋−f faults | view duration 5Δ+2δ / 8Δ+4δ | O(n²) bits per view; coded RBC O(nL+κn² log n) | **0** | None |
| Forget-IT (single shot) | partial synchrony | n = 3f+1 | 3δ | view length 4Δ+3δ | O(n²), constant persistent storage | 0 | None |
| IT-Kuplex (blog), UAC consensus (OPODIS 2026), Quintus | partial synchrony | 3f+1; 3f+1; 5f+1 | 3δ; 3δ; 2δ | 3Δ+2δ; O(Δ) after GST; 2Δ+2δ | O(n²) | 0 | None |
| **Quantum Chorus + Coda** (Quantum Cadence) | partial synchrony, **synchronized clocks**, unreliable channels with retransmission | n = 3f+1 | finality D+2δ after the deadline D (dissemination + 2 vote rounds); speculative one round earlier | fallback: adoption at D+2Δ, then Coda; leaderless first view decides by D+4Δ if inputs agree, else +5Δ in a view with a correct leader | O(n²) per slot on the fast path; Coda O(ckn²) messages per view | **≤ 2** (Vote, PathVote), each covering all proposers; +1 if proposer. **Safety and liveness need none** | None in the paper. "Certificates of ordinary post-quantum signatures can serve" external parties |
| Cadence / Chorus | same clocks, reliable channels | n = 3f+1 | D+2δ; speculative D+δ | fallback through black-box MVBA: ≤ max(t,GST)+5Δ+ℓ_MVBA | n² votes, certificates per proposer | k+1 (one per proposer entry, plus fast vote), BLS-aggregated | Yes with BLS: prefix certificate of 2f+1 signatures, off the critical path |
| **Alpenglow** | partial synchrony | < 20% Byzantine stake, plus ≤ 20% crashed (Assumptions 1, 2; liveness then needs Assumption 3) | min(δ80%, 2δ60%) after Rotor delivery | skip certificate after Δtimeout = 3Δ + block time | O(n²) per slot; 63.8 Mbit/s per node at n = 1,500, 200 ms slots | 2 (NotarVote, FinalVote), BLS | Yes: 368 B fast-finalization or 336 B finalization certificate |
| **Quantumglow** | same | same | same in rounds; +10 ms in simulation | Δtimeout = 4Δ + block time; ParentReady spreads in 2Δ | O(n²); 129 Mbit/s per node at n = 1,500 | 3 one-time hash signatures (952 B, 952 B, 24 B) | **No.** Lemma 73: an O(n) bundle of votes; external proofs add Merkle paths to the on-chain key root |
| Simplex (Chan and Pass) | partial synchrony, PKI | n ≥ 3f+1 | 3δ; block time 2δ | 3Δ timer; expected view-based liveness 3.5δ+1.5Δ | ≤ 4 multicasts per process per iteration (Lemma 3.7); a relayed notarization holds up to n signatures unless aggregated | 2 (vote, finalize or dummy) + forwarding of notarizations | Only with aggregation: Q(x) plus F, each ⌈2n/3⌉ signatures |
| Minimmit | partial synchrony, PKI | n ≥ 5f+1 | 2δ; view advance on 2f+1 votes | 2Δ timer | O(n²) | 1 | L-notarization, n−f signatures |
| **Anza MCP gadget** over any Π_ab | partial synchrony, synchronized clocks | τ = n/5 | Π_ab latency + 2Δ of timed phases before it + reveal after it ("5 rounds", 4 with co-located relays) | leader can only drop the whole slot | shreds ∝ total block size; each block carries ≥ μ·n_relay attestations × n_prop (commitment, signature) pairs | proposer 1, relay 1, leader 1; **verifiers check O(n_relay·n_prop) signatures per block** | inherits Π_ab |
| Prefix Consensus multi-slot | partial synchrony | n ≥ 3f+1 | amortized 4δ to commit (synchronized starts); 8δ per sequential slot | 2(f+1)Δ + (5f+7)δ worst case | good case O(n²) messages, O((κh+κs)n³ + cn²) bits; worst O(n³), O(κn⁴) | one per round plus, in the optimised version, **one threshold share per vector coordinate** | QC₃ proofs, BLS threshold |
| Mysticeti-C | partial synchrony | n = 3f+1 | 3 message delays | skip pattern, timeouts on the round leader | one signed block per validator per round | **1** (the block) | None explicit (certificates are DAG patterns) |
| Sailfish++ | partial synchrony | n = 3f+1 | leader vertex 3δ optimistic; mean 5.6δ / 7.9δ | 8Δ+5δ / 5Δ+4δ | **O(n³)** bits per view | 0 | None |

Row sources.
- Generic Simplex: [READ 2609.32985 Table 1; Thm B.17; Thm C.1; Thm C.9 ("at most 13(n−t)(n−1) ≤ 13n(n−1) point-to-point messages"); Thm D.2; Thm E.1; Thm F.5 and Table 3 ("Unlike with the eventually synchronous implementations, Consistency depends on the timing assumptions")].
- Simple-IT: [READ 2606.14404 Table 1, Table 2, Table 3, Lemma 11, Lemma 12, Cor. 5, §2.4].
- Forget-IT: [READ ePrint 2026/355 abstract; view length from 2606.14404 Table 1]. IT-Kuplex: [READ decentralizedthoughts 2026-06-05 post, theorem statement]. UAC: [READ 2611.41761 abstract, §1]. Quintus: [READ ePrint 2026/1520 abstract].
- Quantum Chorus: [READ 2610.32803 §3, §4.1 Steps 1 to 6, Fig. 1, Lemma 6, Lemma 9, §5 intro].
- Cadence: [READ 2607.02275 §4.2, §4.3, §6.3; fallback bound from SoK notes to Table 12].
- Alpenglow, Quantumglow: [READ v1.2 Assumptions 1 to 3, §1.3, Table 6, Def. 17, Def. 65, Lemma 69, Lemma 73, Tables 22 and 24, §6.4].
- Simplex: [READ ePrint 2023/463 Thm 2.1, Lemma 3.7; 2609.32985 App. H].
- Minimmit: [READ 2508.10862 abstract, §1; 2609.32985 App. G].
- Anza MCP: [READ 2509.23984 §3.2, §4.1, §5.4].
- Prefix Consensus: [READ 2602.02892 Thm A.15, Thm B.7, App. B.1, C.2 eq. (1)].
- Mysticeti: [READ 2310.14821 abstract, §I]. Sailfish++: [READ 2606.14404 Table 2 and footnotes].

Three things the table hides.
- **Timeout cost of signature-freedom.** With signatures, a view ends in about 3Δ+δ (Simplex). Without, 1/3-VA needs a 7Δ view timer and Simple-IT 5Δ to 8Δ, because parties cannot forward proofs and must wait for totality (2·dt(Δ)+dp(Δ) with dt = 3Δ). A crashed leader therefore costs roughly twice as long. [READ 2609.32985 §3 "Ensuring commits after GST", Table 1; 2606.14404 Table 1]
- **Multiple prepared values are forced.** For n/4 < f < n/3 a signature-free view agreement with prepare delay δ must sometimes prepare two values in one view (Thm C.10, by reduction to the 3-round lower bound for unauthenticated reliable broadcast). Any Lean model of 1/3-VA has `prepared` as a set, and `is_safe` picks a parent by hash among several prepared blocks. [READ 2609.32985 App. C.3, Fig. 1 lines 18 to 25]
- **Commitment is not totalised inside a view.** A party that misses the n−f commit messages commits only "as an ancestor of a later committed block". Totality of commit is Thm B.14 and needs the timeout condition and a later correct leader. [READ 2609.32985 §3.1, Thm B.14]

---

## 2. What "Simple and Fast Signature-Free Blockchain Consensus" proves, figure by figure

Model: n parties, at most f Byzantine, static; pairwise authenticated channels ("can be implemented using symmetric cryptography like HMAC"); reliable delivery; asynchrony for the view-agreement guarantees, eventual synchrony (GST, known Δ) for liveness; local clocks with arbitrary offset and real-time rate; a block's hash "determines a unique parent"; `valid` and `extend` are local. [READ §2, §2.1]

Blockchain consensus properties: Consistency, Totality, Validity, Liveness. [READ §2.1]

View agreement interface: inputs `vote(x)` (at most once, never after requesting disable) and `request_disable()`; outputs `prepared` (growing set), `disabled` (false to true), `committed` (none to one value). Guarantees: VA-consistency, VA-validity, VA-unanimity, VA-totality, VA-fallback-progress. [READ §3]

| Figure | What it is | Theorems that concern it |
|---|---|---|
| Fig. 1 | Generic Simplex: views, round-robin leader, `is_safe`, `propose`, vote rule (line 34), catch-up vote (line 44), timer to `request_disable`, advance on cleared, commit on `committed(v)` | Lemma B.1 to B.3, **Thm B.4 (Consistency), Thm B.5 (Validity)**, Lemma B.6 to B.13, Thm B.14 (Totality), Thm B.15 (Liveness), Cor. B.16, Thm B.17 and Lemmas B.18 to B.22 (latency) |
| Fig. 3 | Shared state and helpers `clear`, `do_commit` | used by every implementation; `do_commit` prepares before committing |
| Fig. 4 | 1/3-VA core: vote, commit on n−f votes ("vote core"), candidate on f+1 votes or on `request_disable`, ready on 2f+1 candidates, the exclusion rule between commit and candidate | Lemma C.2, C.4 (VA-validity), **C.5 (VA-consistency)**, C.6 (VA-unanimity), C.7 (VA-totality), C.8 (VA-fallback-progress), Thm C.1, Thm C.9 (complexity) |
| Fig. 5 | Bracha-style amplification: relay ready on f+1, clear on 2f+1 | Lemma C.3, used by C.5, C.7, C.8 |
| Fig. 6 | Strongly unanimous 1/3-VA (timeout 6Δ) | Def. D.1, Thm D.2, Lemmas D.3 to D.5 |
| Fig. 7 | Fast VA, n ≥ 5f+1 | Thm E.1, Lemmas E.2 to E.8 |
| Fig. 8 | Synchronous 1/4-VA | Def. F.1, Lemmas F.2, F.3, Thm F.4, F.5 |
| Fig. 9 | Minimmit as signed view agreement | Thm G.1 |
| Fig. 10 | Simplex as signed view agreement | Thm H.1 |

So a Lean development of **Figures 1, 3, 4 and 5** covers the n ≥ 3f+1 eventually synchronous protocol only: Generic Simplex instantiated with 1/3-VA. [READ]

- **Safety** of that instance is exactly: Thm B.4 and Thm B.5, which rest on Lemma B.1(b),(e), B.2, B.3 and on two view-agreement properties only, VA-consistency (Lemma C.5) and VA-validity (Lemma C.4), which in turn rest on Lemma C.2(a) to (e). The paper states this dependency itself: "the safety proofs of Appendix B.2 use only VA-consistency and VA-validity, so Consistency and Validity hold for every view timeout". [READ proof of Thm F.4; B.2; C.1]
- A safety proof therefore does **not** cover: VA-unanimity, VA-totality, VA-fallback-progress (C.6 to C.8, C.3), any of B.6 to B.22, the complexity bound C.9, or the necessity result C.10. It also does not cover Fast VA, the 6Δ variant, the synchronous protocol, or the Minimmit and Simplex instantiations. [INFERRED from the dependency above]
- Assumptions a faithful mechanisation must state: n ≥ 3f+1; channels authenticate the direct sender only; thresholds count distinct senders; **vote counts ignore equivocating voters** (Fig. 4 caption, used in Lemma C.2(a) through "a correct party votes only once" and in Thm C.9); a hash names a unique parent; all instances stay active after a party leaves the view. [READ Fig. 4 caption; §3 "all view agreement instances are always active"]
- The paper reports no model checking and no mechanised proof. [RAN `grep -c -E 'TLA\+|TLAPS|[Aa]palache|Isabelle|\bIvy\b|[Mm]odel[- ]check|Lean 4|Rocq|\bCoq\b|mechanized|mechanised|machine-checked|\bQuint\b|Agda|formally verif|formal verif' dl/arxiv-2609.32985.txt` → 0] A Lean safety proof of Figures 1, 3, 4, 5 would be, as far as I found, the first mechanisation of this protocol. [INFERRED; one Kagi query for "view agreement" "Generic Simplex" with TLA+/Isabelle/Lean found nothing]

What signature-freedom assumes and gives up, in the paper's own words and structure:
- Assumes authenticated channels; Appendix A's PKI setting is used only for Figs. 9 and 10. [READ App. A]
- Gives up proof forwarding: "without transferable signatures, parties cannot prove to each other what they saw". Later leaders rely on VA-totality instead of certificates. [READ §1, §3.1]
- Gives up, without saying so, everything that needs a third party: light-client finality proofs, bridges, slashing evidence. The words "light client", "accountab", "slash" do not occur in the paper. [RAN `grep -c -i` on `dl/arxiv-2609.32985.txt` for each: "light client" → 0, "accountab" → 0, "slash" → 0; "evidence" → 4, all in App. G and H ("opposing evidence", "supporting evidence"); "transferable" → 5]
- Fast path: yes, as a different instance (Fast VA, n ≥ 5f+1, 2δ), not as an optimistic path inside the n ≥ 3f+1 protocol. There is no "2δ when few faults, 3δ otherwise" combination in this paper; Simple-IT's Opt-RBC and Kudzu/Hydrangea-style designs give that. [READ §4.2, App. E; 2606.14404 Def. 3]

---

## 3. Which steps can use MACs, and what still needs a transferable signature (question 2)

### 3.1 What the papers establish

- **Everything on the agreement path can be MAC-only.** 1/3-VA, Fast VA, Simple-IT, Forget-IT, Coda and Quantum Chorus prove agreement, validity and liveness from authenticated channels plus hashing. [READ 2609.32985 §2; 2606.14404 §2.1; 2610.32803 §3 "Agreement, proposal inclusion, termination, and halting rest on the authenticated channels and on the hash function"]
- **Data dissemination can be hash-only too.** Erasure-coded reliable broadcast (Cachin and Tessaro style) needs only authenticated channels and SHA-256, with rate about 1/3 at n ≈ 3f. Quantumglow removes the leader's signature from shreds and authenticates the block with one signed block commitment copied through the relays. [READ 2606.14404 §2.4; v1.2 §5.3, Def. 51 to 53]
- **What the signature-free papers leave to signatures:**
  1. *Finality proofs for outsiders.* Quantum Cadence: "Proofs of finality for parties outside consensus, such as light clients and bridges, are outside the scope of this paper; certificates of ordinary post-quantum signatures can serve them, since such a certificate need not be broadcast by every validator." QUASI says the same of the whole family: "they do not inherently produce transferable, publicly verifiable certificates that external clients can independently verify". [READ 2610.32803 §1; 2611.10403 §7]
  2. *Accountability.* Quantum Chorus adds one signature each to Chunk, Vote and PathVote solely so that Lemma 2 (a reverted speculative finalization proves a fault), Lemma 7 (with at most ⌊f/2⌋ Byzantine, a missed fast path yields a proof against a named proposer) and Lemma 8 hold. Coda, the fallback agreement, "uses no signatures at all". [READ 2610.32803 §3, §4.2, §1]
  3. *The proposer's commitment to its payload.* Quantum Chorus keeps the proposer's signature on ⟨j, ρ_j⟩; two signed headers with different roots are the equivocation proof. Quantumglow keeps the leader's signed block commitment for the same reason (Cor. 56, Lemma 57). [READ 2610.32803 Step 1, Lemma 7; v1.2 §5.3]
- **No compact post-quantum quorum signature exists.** DQS: "No constant-size post-quantum quorum signature is known: all candidates grow with the number of signers and are slow to aggregate." Alpenglow v1.2 Table 12 at about 1,000 signers: Lemur ≈ 185 KB and ≈ 1 s to aggregate; leanMultisig ≈ 400 KB and 2 to 3 s; Falcon-512 + LaZer ≈ 70 KB, ≈ 500 ms to aggregate, ≈ 250 ms to verify; BLS 48 to 192 B and ≈ 1 ms. [READ DQS abstract; v1.2 Table 12]
- **Two designs remove certificates from the critical path instead of shrinking them:** DQS/Quantumglow (weak certificate = local event, approvals from > f weight create it, > 2f+c approvals make it "strong" and common to all correct nodes within 2Δ, Lemma 3) and Quantum Chorus (Bracha-style Finalized messages at f+1 and 2f+1). Both are the same echo/ready idea as Fig. 5 of 2609.32985. [READ DQS Def. 6, 7, Lemma 1 to 3; 2610.32803 "On halting"; 2609.32985 Fig. 5]
- **Compact external attestations, new in late 2026 (leads, partly read):**
  - QUASI: each party authenticates only d symbols of an error-corrected statement with a hash-based one-time signature; 2f+1 non-conflicting shares attest. Reduction in per-party share size m/d: 16× at d = 2 needs n ≥ 862 (f ≥ 287) against a fully adaptive adversary, 10.7× at d = 3 needs n ≥ 310, 3.2× at d = 10 needs n ≥ 52. Security is weak-f-unforgeability: honest parties sign only one pre-validated statement per context. No implementation. Still O(n) shares. [READ 2611.10403 abstract, Thm 2, §6.1, Table 2, §8]
  - SILMARILS-MV: information-theoretic multi-verifier signatures with dealer-free issuance by perfectly secure MPC (t < n/3); "threshold notarization" gives a finality certificate of 32(ω+1) bytes where "honest shares are released only on decided values"; 71 KiB of authentication traffic per validator per block at n = 1,000 in an analytic model. Costs stated by the authors: verification keys are secret and verifiers must be admitted by the committee; key material is consumed per signature; issuance needs synchronous private channels. So it is not a public light-client proof. [READ 2610.31814 abstract, Table I, §I.B; nothing past §III]
  - Aerie (ePrint 2026/2501, Falcon aggregation) is cited by Quantum Cadence as the aggregation state of the art; it is in the ePrint mirror and I did not read it. [READ citation only]

### 3.2 What follows for a chain that signs only where needed

All of this subsection is `[INFERRED]`; the arithmetic uses ML-DSA-65 = 3,309 B per signature (lane brief) and the quorum sizes of the papers.

1. **Size of a naive ML-DSA finality certificate.** n−f signatures: 67 × 3,309 B ≈ 222 KB at n = 100; 135 × 3,309 B ≈ 447 KB at n = 200 (135 is the quorum Quantum Cadence simulates). Signed Simplex needs two such sets (Q(x) and F), about 443 KB at n = 100. Fine as a fetched object, not as something every validator broadcasts every block. This is exactly the distinction Quantum Cadence draws.
2. **Signing only the commit message of 1/3-VA gives a sound finality certificate at n−f signatures, not fewer.**
   - A correct party sends ⟨commit, x⟩ only on a vote core for x, and any two vote cores are for the same value (Lemma C.2(a)). So at most one value per view ever receives a correct commit message.
   - If n−2f correct parties have sent ⟨commit, x⟩ in view v (which n−f signed commits guarantee), the counting in the proof of Lemma C.5 applies verbatim: any 2f+1 candidate senders intersect them, and a commit sender never sends a candidate for another value or ⊥. So no other value is prepared in v and v is never disabled, whether or not any correct party has itself committed.
   - Then `is_safe` forces every later prepared block to descend from x (Lemma B.3's argument), so x is in every later committed chain.
   - With only f+1 signed commits the argument fails: one correct commit sender leaves 2f correct parties plus f Byzantine free to send 2f+1 candidates for ⊥ and disable the view.
   - I did not find this stated in the paper; it is a small extension of Lemma C.5 and should be proved in Lean before it is relied on.
3. **Signing only commits does not give accountable safety.** If more than f validators are faulty, a committed view can be bypassed through 2f+1 unsigned candidate/ready messages for ⊥, leaving no transferable evidence. Two conflicting certificates in the *same* view do convict n−2f double-signers; conflicts *across* views convict nobody unless candidate and ready (or at least "candidate ⊥") are also signed. Quantum Chorus has the same gap by design: its accountability lemmas concern the fast path and proposers, and Coda is unsigned. Accountability "with an external judge" in the pqois sketch therefore needs a decision about which fallback messages are signed; no paper in this lane proves forensic support for a signature-free protocol.
4. **Per-validator cost of "≤ 2 signatures per slot".** 2 × 3,309 B to each of 199 peers at 10 slots per second is about 105 Mbit/s of signature bytes per validator at n = 200. Quantum Cadence's own simulation: chunks ≈ 180 Mbit/s of each validator's upload, and 5,000-byte signatures add at most 16 ms of latency on 1 Gbit/s links. [arithmetic INFERRED; simulation READ 2610.32803 §7]
5. **Hash-based one-time signatures fit the vote path better than lattice signatures, if key distribution is paid up front.** Quantumglow's WOTS-TS at w = 32, T = 781: 952 B, sign ≈ 202 µs, verify ≈ 7.5 µs (1,000 signatures in 7.5 ms on one core); votes with no payload beyond (type, slot) are a single 24-byte preimage. One-time use is enforced by the protocol's own "never vote twice in a slot" rule. Cost: every validator sends 13 × 18,000 × 24 B = 5.36 MB of one-time public keys to every other validator before each epoch, rooted on chain. [READ v1.2 Table 13, Table 14, Fig. 15, "Key Management"]

---

## 4. Multiple concurrent proposers (question 3)

### 4.1 How each protocol turns several proposals into one block

| Protocol | Family (SoK) | Reconciliation | Censorship result, with assumptions | Hiding |
|---|---|---|---|---|
| Cadence, Quantum Cadence | fixed proposal vector | per slot a vector of k entries, each a Merkle root or ⊥; "translation" removes invalid, dedups, orders (e.g. by priority fee) | **Proposal inclusion**: in a slot whose start D−Δ ≥ GST + G, the block contains every correct proposer's proposal (Chorus Lemma 10; Quantum Chorus Lemma 3). c-censorship resistance (Def. 3) for the framework (Lemma 3 of App. B) | Cadence: until the deadline (Def. 4, Lemma 7). Quantum Cadence: none |
| Anza MCP gadget | selected collection | leader's block = ≥ μ·n_relay relay attestations; a batch is in if ≥ φ·n_relay relays attest one commitment; union ordered deterministically | **Selective-censorship resistance** (Def. 9, Thm 2, w.o.p., Π_ab secure at n/5): for T_s ≥ GST either the slot is empty or every transaction input to an honest node by T_s is in. A leader can censor only by dropping the whole slot | Until valency (Def. 11, Thm 4) with K = T = n_relay/5 |
| Prefix Consensus | fixed vector, ranked prefix | proposals ordered by a ranking; committed vector is a prefix; blamed proposer demoted to the end | **f-censorship resistance** (Def. 2.7, Thm B.5): after GST at most f slots omit an honest input, and the adversary chooses which. Leaderless termination (Thm B.6) | none ("orthogonal to privacy") |
| Mysticeti and other DAGs | causal DAG | commit a leader block, order its causal past | eventual inclusion only | plaintext |
| Alpenglow, Simplex, Generic Simplex, Simple-IT | none | one leader per slot | rotation only | none |
| Gatling | persistent streams | K staggered instances of a black-box atomic broadcast, deterministic interleave | eventual | plaintext |

[READ 2607.02275 §2.2, §4.4, §6.2, App. A.3; 2610.32803 §2, Lemma 3; 2509.23984 §2.4, §3, §4; 2602.02892 §2.4, §8, App. B; SoK §3, Tables 2 and 3; Gatling abstract]

What the authors say about DAGs, which the pqois sketch treats as the same family as Cadence:
- Cadence: "DAG-based consensus protocols also have multiple proposers, but these designs provide different properties since there can exist an advantage in conditioning one's proposal on the others'"; and, citing Garimidi et al., "amending them to provide short-term censorship resistance is not straightforward, as it appears to require giving up the optimistic responsiveness". [READ 2607.02275 fn. 2, §9.2]
- Garimidi, Neu, Resnick on Mysticeti: an anchor cannot censor a block that enough nodes voted for, "However, honest nodes only wait to hear from 2f+1 other nodes before advancing to the next round, so even honest nodes that announce their blocks on time might still be missed". A fixed timeout instead of responsiveness would fix it. "None of these DAG-based protocols satisfy hiding". [READ 2509.23984 §1.2]
- SoK Table 3: Mysticeti-C inclusion "Eventual", hiding "Plaintext", last-look protection "No". The one DAG with hiding is Fino ("order, then decrypt": 2 DAG rounds to order plus one to open). [READ SoK Table 3, Table 15]
- **Cadence is not a DAG.** It is one independent single-shot consensus per slot, with no parent links at all ("Slots do not chain"). [READ 2607.02275 §1 Idea 1]

### 4.2 How proposals are hidden, and what the definitions actually promise

- **Cadence: threshold IBE to the slot, opened at the deadline.**
  - Identity = slot; Boneh–Franklin IB-KEM; pad K = H_pad(Z, s, P, ctx); payload XOR pad; "validators release shares of the slot secret key"; threshold f+1; "a single set of f+1 shares opens every message encrypted for that slot". [READ C.2, §4.1]
  - The share travels with the first-round vote at the deadline; with early voting the share is "decoupled from its vote" and still sent at the deadline. [READ §4.2 Fig. 8, §7.2]
  - The definition is deliberately weaker than "hidden until decided". App. A.3: the stronger notion "could be realized, [but] would add significant latency"; instead the adversary may "use the contents of the honest proposals to influence the decided set of included proposals". The ideal functionality hands all honest proposals to the simulator "when the deadline passes", and only later does the simulator choose the included set. [READ App. A.3, Def. 4]
  - The SoK records the consequence: Cadence "restricts new reactive proposals while leaving selection among previously eligible faulty candidates possible"; hiding "Until slot deadline", last-look protection "New bodies only". [READ SoK §5, Table 2]
  - Excluded proposals are opened too: the key is per slot, not per included proposal. [INFERRED from C.2; same point as L19 §2 last table row]
- **Anza MCP: hiding erasure code to relays, opened after the decision.**
  - Reed–Solomon with T random symbols appended (packed secret sharing), under a hiding vector commitment; one shred per relay over private links; "any set of T shreds" is distributed independently of the message. [READ Def. 3, 4, Lemma 2, 4]
  - "Only after consensus has been reached on which proposers' batches are to be included ... do relays broadcast their stored shred packets." [READ §3.2.5]
  - Parameters for τ = 1/5: μ = 4/5, φ = 3/5, γ = 2/5, K = T = n_relay/5. Liveness needs f_relay ≤ (φ−γ)n_relay, censorship resistance f_relay ≤ (μ−φ)n_relay, hiding f_relay ≤ T. All but safety hold only with overwhelming probability over relay sampling; with n_relay = 512, f = 0.15 and γ = 0.3, φ = 0.55 the liveness and censorship failure probabilities are about 10⁻⁹ per slot. [READ §4.1, Lemma 5, §5.1]
  - If relays withhold after attesting, reconstruction blocks; a "batch-skip certificate" gadget is sketched, not specified. [READ §5.2]
  - Timing assumption: synchronized clocks and a fixed schedule, proposers at T_s−2Δ, relays at T_s−Δ, leader at T_s. This is what lets "by T_s" mean something, and it is why the construction is not optimistically responsive. [READ §2.2, §3.2.1 to §3.2.4]
  - It is hash-only and keyless, so it is already post-quantum for hiding; what is not post-quantum-cheap is the attestation layer (next point). [INFERRED]
  - Signature load: each relay attestation is a signed map from proposer to (commitment, proposer signature); the block carries at least μ·n_relay of them, and every node verifies all inner and outer signatures. With n_relay = 512, μ = 0.8 and 16 proposers that is about 410 × 16 ≈ 6,500 proposer signatures per block before deduplication, about 21 MB of ML-DSA-65 if carried naively. [READ §3.2.3 to §3.2.5 for the structure; arithmetic INFERRED]
- **The user's transaction is in the clear at its proposer in both designs.** Both papers say so and both say client-side encryption composes but is a different thing. [READ 2607.02275 §7.3; 2509.23984 §2.4.3 and fn. 5]
- **Later Solana work moved to pairings for this**: weighted batch threshold encryption (ePrint 2026/2053) and Constellation, which ships without cryptographic hiding. That is L16 §8; I did not re-read it.

### 4.3 Where a per-validator release share bound to (round, digest) can ride

L19 §2.1 gives the rule: the share may ride on a vote only if an honest validator sends that vote for at most one binding per context, f+1 honest such votes make the binding univalent, and the release threshold equals the finalization quorum. L19 covered Tendermint, the HotStuff family, MonadBFT, Alpenglow and Cadence. It did not cover the signature-free protocols or Minimmit. The rows below are `[INFERRED]` from the cited lemmas and are not checked by replay or mechanisation.

| Protocol | Message that can carry the share | Binding needed | Threshold | Why (lemma used) | Added latency |
|---|---|---|---|---|---|
| Generic Simplex + 1/3-VA | ⟨commit, x⟩ (third message: propose, vote, commit) | **view alone suffices**; (view, H(x)) also fine | n−f | Only one value per view can get a correct commit (C.2(a)). If x is not univalent, fewer than n−2f correct parties sent commit (else §3.2 item 2 makes it univalent), so the adversary holds at most (n−2f−1) + f < n−f shares | 0: the n−f commits that commit x carry the n−f shares |
| Generic Simplex + 1/3-VA | ⟨vote, x⟩ | any | none is safe | All correct parties can vote x, x is prepared, and the view is still disabled by f Byzantine plus f+1 correct parties that timed out before their vote core; the next leader then skips x. The adversary sees every honest share | — |
| Fast VA, Minimmit (n ≥ 5f+1) | the single ⟨vote, x⟩ | **must include H(x)**: honest parties vote different values under an equivocating leader, and view-only shares would pool | n−f | With n−2f correct voters for x, at most 2f others exist, so no other value reaches 2f+1 votes and no voter reaches the 2f+1 opposing evidence needed to disable (proofs of E.5, G.1) | 0, and commit is 2δ |
| Signed Simplex | ⟨finalize, v⟩ | view | ⌈2n/3⌉ | finalize is sent only after a notarization and never with a dummy vote (App. H); same shape as Alpenglow's FinalVote | 0 |
| Quantum Chorus | PathVote whose entries are all fast | (slot, meta-block) | 2f+1 | f+1 correct fast entries for v_j lie in every clean set of 2f+1, so every correct validator adopts v_j and Coda's strong unanimity outputs it (Steps 4 to 6) | 0 against full finality; one round after speculative finality |
| Quantum Chorus | Vote at the deadline | slot | f+1 (Cadence's choice) | not outcome-conditional: opens whatever is later included or excluded | 0 |
| Alpenglow / Quantumglow | FinalVote(s) | slot | ≥ 60% stake | L19 §2 row; in Quantumglow FinalVote is already a 24-byte one-time preimage reveal | 0 against the 60% path, +1 round against 80% fast finality |
| Anza MCP | relay's shred broadcast | per batch | γ·n_relay to decode, T to hide | released after Π_ab output | +1δ after finality |

Relation to L12 §1.3. L12's Tendermint execution works because one height has many rounds and an honest process may precommit different values in different rounds, so shares bound to (height, outcome) pool across rounds. In Generic Simplex the unit is the view, each view is its own agreement instance, and an honest party sends at most one commit per view, for the view's unique vote-core value. A share bound to the view is therefore the analogue of L19's "(h, round, block)" binding, not of the unsafe "(h, X)" one. The pooling failure reappears only in the one-vote 5f+1 protocols under an equivocating leader, which is why those rows require the digest. [INFERRED from L12 §1.3, L19 §2, and Lemma C.2(a)]

Three consequences for pqois.
1. **In the n ≥ 3f+1 two-vote protocols the release share can be a precommitted hash preimage per view**, because the second vote names (or implies) a unique value. This is the same object as Quantumglow's "0-bit message" signature: 24 to 32 bytes, verified by one hash against a commitment published before the epoch. In the n ≥ 5f+1 one-vote protocols the share must be bound to the digest, which a precommitted preimage cannot be; it then costs a real one-time signature over the digest (952 B in Quantumglow's parameters) or a key derived per (view, digest). So the faster 5f+1 path is the more expensive one for release. [INFERRED from C.2(a), E.5; READ v1.2 "Signing 0-bit Messages"]
2. **A view-bound share certifies "view v committed its unique value", not which block.** An outside verifier still needs something that names the digest. L10 §2f found the same for Quantumglow's FinalVote. [INFERRED; READ L10 §2f]
3. **Release on the locked vote costs no round in these protocols**, so the "significant latency" that Cadence gives as the reason for deadline release (App. A.3) is one vote round relative to *speculative* finality, not relative to full finality. Cadence measured f+1 shares arriving "5 ms after speculative finalization" with deadline release; riding on the second-round vote would instead deliver 2f+1 shares at full finality, 219 ms against 167 ms in their simulation. [READ 2607.02275 §8; comparison INFERRED]

A related design worth reading for the beacon item of the sketch: ML-FVS ("Beyond Leaderless", Abraham et al., November 2026) has two leaders per view, each replica sends one signed vote containing both proposals it saw plus a beacon share, and the beacon revealed after voting ranks the leaders in hindsight; "honest replicas fix their vote sets before processing shares released at the voting deadline". n = 3f+1, a final certificate by s_v+3Δ with probability ≥ 1/2 in a good view. It is a signed protocol with fixed 3Δ views. [READ decentralizedthoughts 2026-11-08 post only; the paper not read]

---

## 5. Measured numbers (question 4)

| Paper | Setup | Result |
|---|---|---|
| Simple-IT §5 | 50 nodes, GCP c2-standard-16 (16 vCPU, 64 GB), 5 regions on 3 continents (RTT 30 to 260 ms), 512-byte synthetic transactions, blocks up to 50 MB, no execution; latency = mean time to the 25th-earliest commit | Mempool-Simple-IT 170,000 tx/s (≈ 87 MB/s) at ≈ 0.7 s; Dispersed-Simple-IT ≈ 120,000 tx/s (61 MB/s) before saturation, at most 10% slower than BLS DispersedSimplex (≈ 35 ms, from waiting for 40 votes instead of 34 and from not forwarding certificates); **ML-DSA-65 DispersedSimplex ≈ 2× the latency of even the slowest Simple-IT variant at the 1 s point**; ≈ 0.6 Gbit/s per node at 170k tx/s (mempool), ≈ 1.3 Gbit/s at 120k (dispersed); recovery from one skipped proposal ≈ 10 s with a 3 s timer; Reed–Solomon (18 data, 32 parity) on a 50 MB block: 212 ms p50 to encode, 42 ms to reconstruct |
| Quantum Cadence §7 | simulation, 200 equal-stake validators placed by Monad's stake geography (1 Oct 2026), 1 Gbit/s links, 100 ms slots, 500 KB of proposals per slot split over 5, 20 or 100 proposers, fast path only, no faults, no computation, 200 trials | ≈ 200 ms mean from proposer broadcast to finality with 20 proposers; speculative 145 to 155 ms; 5,000-byte signatures add ≤ 16 ms; Chorus (BLS) up to 19 ms faster at 5 or 20 proposers, Quantum Chorus up to 18 ms faster at 100 proposers; chunks ≈ 180 Mbit/s of upload in every configuration |
| Cadence §8 | simulation, Monad mainnet's 200 validators (83 city/ASN groups, RIPE Atlas RTTs, June 2026), 5 proposers, propagation delays only | finalization 219 ms mean, speculative 167 ms; with early voting 191 and 137 ms; mean proposer lead time 104 ms; end to end 269 ms at a 100 ms block interval; no tail percentiles |
| Alpenglow v1.2 §6.4 to §6.5, DQS §6 | simulation with Solana's stake distribution (epoch 780; ≈ 750 nodes in April 2026), measured link latencies, 1 to 100 Gbit/s stake-weighted uplinks, no execution | Alpenglow median finalization ≈ 130 ms with random leaders (≈ 110 ms with the leader in Zurich); Quantumglow ≈ 140 ms; vote traffic 63.8 Mbit/s (BLS) against 129 Mbit/s (Quantumglow) per node at n = 1,500 and 200 ms slots; at n = 10,000 Quantumglow 21.8 MB per node per slot against 30.1 MB for aggregate BLS |
| Minimmit §7 | simulation, 50 processors over ten AWS regions | view latency 146 ms, block latency 220 ms (Simplex 194 and 299 ms; Kudzu 190 and 220 ms) |
| Mysticeti | AWS m5d.8xlarge, 13 regions, 10 and 50 validators; and Sui mainnet, 106 validators | over 200,000 tx/s at ≈ 0.5 s commit on the WAN; Sui p50 latency 1.9 s to 400 ms on switching from Bullshark |
| Gatling (abstract) | Simplex instances, global cluster in Asia, Europe, North America | 244 ms end-to-end transaction latency, 50 ms slots |
| Sailfish++ (intro) | GCP, 5 regions, e2-standard-4 (4 vCPU), 50 nodes | 67% lower latency than signed Sailfish at 100,000 tx/s |
| Anza MCP, Prefix Consensus, Generic Simplex, Forget-IT, Quintus, UAC | — | **no evaluation in the paper** |

[READ 2606.14404 §5, Tables 5 and 6; 2610.32803 §7; 2607.02275 §8; v1.2 §6.4, §6.5, Tables 22, 24, 25; DQS Fig. 7; 2508.10862 §1 and Table at lines 847 to 849 of the text; 2310.14821 abstract, §I, evaluation "Experimental setup"; 2606.18220 abstract; 2505.02761 §1]

Only Simple-IT and Mysticeti (and Sailfish++, Gatling) are measurements of running code. Cadence, Quantum Cadence, Alpenglow, Quantumglow and Minimmit numbers are simulations of propagation delay. [READ, as described in each evaluation section]

---

## 6. Mechanised proofs and model checking (question 5)

| Protocol | What exists | By whom | How I know |
|---|---|---|---|
| Generic Simplex / 1/3-VA / Fast VA | nothing in the paper | — | [RAN the grep of §2 → 0] |
| Simple-IT | nothing in the paper | — | [RAN same grep on `dl/arxiv-2606.14404.txt` → 0] |
| Optimistic RBC and Sailfish++ | PlusCal/TLA+ with TLC on finite configurations for both; Ivy plus Isabelle/HOL proof of safety and liveness of the optimistic RBC for any n | Losa (Zenodo artifact) | [READ 2505.02761 §1 "Formal specifications, model-checking, and mechanically-checked proofs"] |
| TetraBFT (single shot) | TLA+ with Apalache: inductive invariant implying agreement, 4 nodes, 1 Byzantine | Yu, Losa, Wang | [READ, snippet of arXiv 2405.02615] |
| Simplex (Chan and Pass) | TLA+/TLAPS and Lean 4 proofs of agreement and termination, no `sorry`, no Mathlib; AI-generated; three probabilistic steps left on paper | hvanz/consensus-proofs | [READ repository README] |
| Simplex | Lean 4 formalization in progress of the paper's 12 numbered statements | NyxFoundation/simplex-fv | [READ repository README: "Build toward a machine-checked formalization"] |
| Minimmit | Quint model with nine safety invariants, N = 6 or 7 (not mentioned in the paper itself) | Commonware | [READ, snippet of commonware README; RAN same grep on the paper → 0] |
| Mysticeti | Rocq model and safety and liveness proof by refinement to LiDO-DAG, of a *modified* protocol, after finding flaws in the original specification | Qiu, Xiao, Shao (Yale), IEEE S&P 2026 | [READ, snippet of the paper's abstract] |
| Mysticeti-style uncertified DAG | Lean 4 + Mathlib: safety with no network assumption, chain quality, liveness from "eventual DAG synchrony"; variants for 5f+1, 3f+2p−1, hybrid faults. README warns it was "co-written with heavy LLM assistance" | gdanezis/lean-dag | [READ repository README] |
| DAG protocols generally | TLA+/TLAPS reusable framework | arXiv 2407.02167 | [READ, snippet] |
| Alpenglow | community TLA+ models (TLC on 4 to 16 nodes, Apalache) | KetanParmar02, iamaanahmad on GitHub | [READ, snippets; not official, not checked] |
| Cadence, Quantum Cadence, Anza MCP, Prefix Consensus, Forget-IT, Quintus, UAC, Gatling, Kudzu, and the Mysticeti paper itself | nothing in the papers | — | [RAN the same grep on each of the eleven texts in `E-work/` → 0 for every one] |

A survey exists: "Systematization of Knowledge: Formal Verification of Consensus Protocols", arXiv 2608.21935 (not read). [READ, snippet]

---

## 7. Ranking for pqois (question 6) — INFERRED

All of this section is my inference. Each line names the facts it rests on.

**1st: (c) + (d) together — a slot-based fixed proposal vector with a signature-free agreement path (the Quantum Chorus shape), with the release share on the second-round vote.**
- It is the only published design that has multiple proposers, per-slot proposal inclusion, and no certificate or signature on the safety path. [§1 row; 2610.32803 Lemma 3, §3]
- Signature count is independent of the number of proposers (≤ 2 per validator per slot). [Lemma 6]
- A fixed vector fixes at sealing time which slot a proposal belongs to, so a slot key or per-view share has a definite meaning. [SoK §3.1; §4.3 above]
- Its second-round vote is a locked vote in L19's sense, so release can be outcome-conditional at no extra round. [§4.3]
- Risks: the scheduler (Conductor) for the post-quantum version is "outline[d] ... but [not] specif[ied] in full or analyze[d]"; it needs synchronized clocks; a single partially disseminated proposal forces the whole slot to fallback (Coda, built on Forget-IT), and the SoK notes fallback risk grows with the number of proposers; hiding is absent; nothing is mechanised or implemented. [2610.32803 §6; SoK §6.1; §6 above]

**2nd: (d) signature-free view agreement with one leader per view (Generic Simplex + 1/3-VA).**
- Smallest and best-understood object: 5 properties, a 2-lemma safety proof, optimal 3δ, 2δ blocks, O(n²). ember already has its safety in Lean. [§2]
- The view-agreement abstraction is the reusable part: the same outer protocol runs Simplex, Minimmit, Fast VA and a synchronous variant, so a later change of resilience or of signed versus unsigned votes does not touch the Lean safety proof of Fig. 1. [2609.32985 App. E to H]
- The release share rides on ⟨commit, x⟩ and can be a per-view hash preimage. [§4.3]
- Missing: multiple proposers, any censorship guarantee beyond rotation, hiding from the leader, evaluation, liveness mechanisation, accountability. Views with a crashed leader cost 7Δ. [§1]
- The route from here to 1st place is to let the value be a proposal vector agreed by per-proposer voting at a deadline; that is what Chorus does, and it replaces the leader's proposal and `is_safe` with a different fallback. It is not a parameter change of Generic Simplex. [INFERRED from comparing Fig. 1 with Quantum Chorus Algorithm 1]

**3rd: (c) signed Simplex-family or Alpenglow-style with multiple proposers per slot.**
- Alpenglow/Quantumglow is the most complete post-quantum engineering account (one-time hash signatures, key distribution, MTU budget, bandwidth). Its approval pattern removes certificates. [§3.1, §3.2 item 5]
- But the fault model is 20% + 20%, and its multiple-proposer layers (the Anza gadget, Constellation) add an attestation phase with O(n_relay·n_prop) signatures per block, two extra rounds (Cadence §1, §9.2 on Constellation and AMP), and resilience n/5. [§1 row; §4.2]
- Chorus proper needs BLS aggregation for per-proposer certificates. [2610.32803 §1]

**4th: (b) signed Simplex-family with one leader per view.**
- Best mechanised (Lean, TLAPS, Quint). [§6]
- Notarizations must be forwarded on the critical path; with ML-DSA-65 that is ≈ 222 KB per forwarded certificate at n = 100, and the one measurement available shows about 2× latency for ML-DSA-65 DispersedSimplex against signature-free Simple-IT. [§3.2 item 1; §5]
- No multiple proposers.

**5th: (a) uncertified DAG with implicit certificates.**
- In its favour: one signature per block and no certificates, 3 message delays, production deployment at 106 validators, two independent mechanisations. [§1, §5, §6]
- Against, for pqois specifically:
  - inclusion is eventual, not per round, so "sealed to round r" has no fixed meaning: a block missed by the round-r anchor enters through a later anchor, after a round-r key would have been released. [SoK §3.4 "A vertex outside one selected closure may enter the past of a later anchor"; consequence INFERRED]
  - the authors of Cadence, of the Anza paper and of the SoK all state that DAG protocols give neither short-term censorship resistance nor hiding without giving up responsiveness. [§4.1]
  - votes are implicit in block references, so there is no vote message to carry a share; the share would have to ride on blocks that contain a certificate pattern, one per leader slot per round. [INFERRED from 2310.14821 §II, Fig. 3]
  - every block must carry a transferable signature, because blocks are fetched from third parties; the signature-free alternative (Sailfish++) pays O(n³) bits per view for reliable broadcast of every vertex. [2606.14404 Table 2; first half INFERRED]
  - the original Mysticeti specification had flaws found only by mechanisation. [§6, snippet]

---

## 8. What pqois should adopt, with the theorem or number that justifies it

| Adopt | Justification |
|---|---|
| Keep safety and liveness of ordering free of public-key signatures; authenticate links with MACs keyed by a post-quantum KEM | 2609.32985 Thm B.4, B.5, C.1 (n ≥ 3f+1, 3δ, O(n²)); 2610.32803 §3; Simple-IT measured within 10% of BLS DispersedSimplex while ML-DSA-65 doubled latency (2606.14404 §5); v1.2 §5.7 (ML-KEM-768 channels reused for an epoch) |
| Treat the view-agreement interface (vote, request_disable; prepared, disabled, committed) as the stable internal API and keep the Lean safety proof at that level | Safety of Fig. 1 uses only VA-consistency and VA-validity (proof of Thm F.4); four implementations satisfy it (Thm C.1, E.1, G.1, H.1) |
| Model `prepared` as a set | Thm C.10: a single prepared value is impossible at prepare delay δ without signatures for n/4 < f < n/3 |
| No certificates in messages; totality by f+1 / 2f+1 amplification | Fig. 5 and Lemma C.3; DQS Lemma 3 (2Δ); Quantum Chorus halting gadget, Lemma 5 |
| Sign at most a constant number of messages per slot, each covering all proposers, and only for evidence | Quantum Chorus Lemma 6 (one signature per Chunk, Vote, PathVote); Lemma 7 (accountability with ≤ ⌊f/2⌋ Byzantine) |
| For those signatures, one-time hash signatures indexed by (slot, message type), with one-time keys exchanged before the epoch and rooted on chain; 24 to 32 byte preimage reveals for payload-free votes | v1.2 Table 13 (952 B, verify 7.5 µs), Table 14, Fig. 15 (5.36 MB per validator per 18,000-slot epoch); non-reuse follows from non-equivocation |
| Fixed proposal vector per slot with explicit ⊥ entries, a deadline, and per-proposer yes/no voting | Cadence proposal inclusion (Lemma 10), Quantum Chorus Lemma 3; a silent proposer does not force fallback (2607.02275 §4.2) |
| Release share on the locked second vote (1/3-VA commit, or the all-fast PathVote), threshold n−f, per-view preimage | L19 §2.1 rule; 2609.32985 Lemma C.2(a), C.5 (extension in §3.2 item 2 to be proved); costs no round |
| Finality proofs for outsiders as a separate, fetched object: n−f signed commits now (≈ 222 KB at n = 100 with ML-DSA-65), QUASI or SNARK aggregation later | 2610.32803 §1; QUASI Table 2 |
| Erasure-coded dissemination with Merkle roots, agreement on roots, re-encode check on decode | Chorus §4.4; Simple-IT §2.4; Quantumglow §5.3 (unsigned shreds plus one signed block commitment) |

| Learn from | Point |
|---|---|
| Cadence App. A.3 | State which hiding notion is claimed. "Until the deadline" lets the adversary use honest contents to steer inclusion; "until valency" (Anza Def. 11) does not |
| Anza §4.1, §5.2 | Reveal after decision needs its own liveness story: withheld shares after attestation block the slot; thresholds μ, φ, γ, T each cost a fifth of the relays |
| Prefix Consensus §1.3 | Demote by evidence, never ban: under partial synchrony a late proposer cannot be told from a faulty one |
| SoK §6.2 | Key handoff across committee changes must keep the ability to open pending ciphertexts |
| 2609.32985 Table 1 | Budget 6Δ to 7Δ per crashed leader in a signature-free protocol |

| Avoid | Reason |
|---|---|
| Per-proposer quorum certificates, nested certificates, attestation maps inside blocks | Chorus FastQC per proposer; Prefix Consensus QC₃ of size O(n³) unoptimised; Anza attestations: all scale signatures with proposers × validators |
| Releasing on the first vote if the goal is "opens when consensus on the round is reached" | 1/3-VA vote row in §4.3; L19 rows for prevote, first vote, NotarVote |
| A view-only share in a 5f+1 one-vote fast path | §4.3 consequence 1 |
| Assuming a compact post-quantum certificate will be available for the critical path | DQS abstract; v1.2 Table 12 |
| Calling Cadence a DAG protocol, or expecting Mysticeti to give Cadence's guarantees | §4.1 |

---

## 9. Contradictions with the pqois sketch

1. **"Multiple-concurrent-proposer DAG consensus (Mysticeti / Cadence style)" names two different families.** Cadence is a fixed proposal vector with unchained single-shot slots and proves per-slot inclusion and hiding; Mysticeti is a causal DAG with eventual inclusion and plaintext blocks. Cadence's authors explicitly separate themselves from DAGs. [READ 2607.02275 fn. 2, §9.2; SoK Tables 2, 3]
2. **"Hash-based votes and compact certificates": the first half is done, the second does not exist.** Quantumglow has hash-based votes; no compact post-quantum certificate is known, and both post-quantum designs published in 2026 removed certificates from messages rather than compacting them. [READ DQS abstract; v1.2 §5.1; 2610.32803 abstract]
3. **"Threshold-release shares ... carried on locked votes" is not what the one MCP protocol with sealed proposals does.** Cadence releases at the deadline on the first vote at threshold f+1, by design, and defines hiding accordingly. The sketch's rule is stronger and, by §4.3, costs no round against full finality; it has no published instance in an MCP protocol. [READ 2607.02275 C.2, App. A.3]
4. **"Accountability with an external judge" conflicts with full signature-freedom.** No signature-free protocol in this lane offers transferable evidence of a safety violation; Quantum Chorus's evidence covers proposers and the fast path with ≤ ⌊f/2⌋ faults, and its fallback is unsigned. [READ 2610.32803 Lemma 7, 8, §1; §3.2 item 3 INFERRED]
5. Not a contradiction but a gap: ember's minidregg choice (signed commits only) yields a sound finality certificate only at n−f signatures and only by an argument the paper does not state (§3.2 item 2).

---

## 10. What I did not read

- Proof appendices A and B of Quantum Cadence (agreement, speculation, Coda's lemmas 11 to 14). I rely on the lemma statements and the protocol text; the "univalent after f+1 fast entries" row in §4.3 follows the protocol's Steps 4 to 6 and is unchecked against their proof.
- Cadence's Conductor (§5, App. D) beyond theorem statements; Chorus's algorithms 2 to 6 and proofs.
- Anza MCP §1, §1.1, §2.1.1, §2.1.2 (signatures, vector commitment construction) and Algorithm 3/4 line by line; I read the prose description and analysis.
- Prefix Consensus App. A proofs, App. C.3, App. D (2-round protocol for 5f+1, graded consensus).
- Alpenglow v1.2 §1.4, §2.1, §2.7 to §2.9, the safety and liveness proofs beyond theorem and lemma statements, §4, §6.1, §6.2.
- QUASI §3 to §5 (construction and analysis) and appendix.
- SILMARILS-MV beyond §III; its security theorem and evaluation are taken from the abstract and Table I.
- Forget-IT, Quintus, Mysticeti, Minimmit, Sailfish++: beyond abstract, introduction and the evaluation lines quoted. Kudzu, Hydrangea, Gatling, Multimmit, Hermes, the UAC paper beyond §4's start: abstracts only. Hydrangea I did not open at all.
- "Beyond Leaderless" (ML-FVS) and "Two Round Information-Theoretic Chained BFT at n = 5f−1": the Decentralized Thoughts posts only. The second claims a signature-free chained protocol at n = 5f−1 with block latency 2δ and view latency 2Δ+2δ, which would improve on Fast VA's n ≥ 5f+1; blog post, no paper found.
- Aerie (ePrint 2026/2501), the SoK on formal verification (arXiv 2608.21935), "Domain Specific Post Quantum Signatures" (2609.24689) beyond the abstract and budget tables.
- The mechanisation repositories themselves: READMEs only for three; search snippets for the Rocq Mysticeti paper, Commonware's Quint model, TetraBFT and the Alpenglow TLA+ models.
- `~/dev/minidregg` and `~/dev/breadstuffs`: not opened (other sub-lanes). Every statement here about what a Lean development "would cover" is about the paper, not about ember's code.
- Constellation, weighted batch threshold encryption (2026/2053), Sedna, Fino: L16 covers the first three; I cite Fino only through the SoK.

## 11. Files added to paperbin / WANTED

Added to `~/paperbin/` (each with a `pdftotext -layout` `.txt` beside it; none was present before, checked by arXiv id):
- `2026-losa-wang-xiang-yu-simple-fast-signature-free-blockchain-consensus-generic-simplex-2609.32985.pdf`
- `2026-yu-villacis-losa-xiang-wang-simple-it-signature-free-bft-2606.14404.pdf`
- `2026-xiang-tonkikh-spiegelman-prefix-consensus-censorship-resistant-bft-2602.02892.pdf`
- `2026-fernandez-pinto-bravo-chockler-gotsman-optimal-signature-free-consensus-uniform-adopt-commit-2611.41761.pdf`
- `2026-bagheri-khodaiemehr-feng-silmarils-mv-it-secure-multi-verifier-signatures-2610.31814.pdf`
- `2026-chou-lewis-pye-ogrady-minimmit-fast-finality-2508.10862.pdf`
- `2025-shoup-sliwinski-vonlanthen-kudzu-high-throughput-bft-2505.08771.pdf`
- `2026-shrestha-yu-kate-losa-nayak-wang-optimistic-signature-free-rbc-sailfish-plus-plus-2505.02761.pdf`
- `2025-babel-et-al-mysticeti-uncertified-dags-2310.14821.pdf`
- `2026-scaffino-resnick-neu-gatling-parallel-composition-2606.18220.pdf`
- `2026-lewis-pye-ogrady-clabby-multimmit-2607.21021.pdf`
- `2026-ranchal-pedrosa-et-al-hermes-prefix-consensus-tail-latency-2607.25916.pdf`
- `2026-lie-marsh-domain-specific-post-quantum-signatures-blockchains-2609.24689.pdf`
- `2026-babel-et-al-cadence-extreme-pipelining-multiple-concurrent-proposers-2607.02275.pdf`
- `2026-jalalzai-klenze-komatovic-quantum-cadence-post-quantum-mcp-consensus-2610.32803.pdf`
- `2025-garimidi-neu-resnick-multiple-concurrent-proposers-why-and-how-2509.23984.pdf`

WANTED.md: nothing appended. Every ePrint paper I needed (2023/463, 2023/1916, 2026/355, 2026/1520, 2026/2684, 2026/2501, 2026/2810) is in the mirror.

Working files: `E-work/dl/` (arXiv PDFs and texts, three repository READMEs, three blog pages), `E-work/eprint-*.txt` (four extractions from the mirror). A first attempt to fetch three PDFs wrote nothing useful because of a shell word-splitting slip; I removed my own three misnamed files from `E-work/dl/` and refetched.
