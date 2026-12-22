# L23 sub-lane F: post-quantum votes, quorum certificates, and accountability when certificates are compressed

21 December 2026. Literature lane. Tags: `[READ]` with section/theorem/table, `[RAN]`, `[INFERRED]` (my reasoning or arithmetic), `[READ, snippet]` (search-result excerpt only, page not fetched).

Working files: `<scratch>` (`txt/` extractions, `dl/` downloads).

Sources read, with where each one lives:

| Short name | Source | Local copy | How much I read |
|---|---|---|---|
| QUASI | Ioffe, Malkhi, arXiv 2611.10403v3 = ePrint 2026/2810 | `~/paperbin/2026-ioffe-malkhi-quasi-pq-quorum-attestation-2611.10403.{pdf,txt}` and `~/paperbin/eprint-2026-2810-quasi-...{pdf,txt}` | all, incl. Appendix A |
| Det-QUASI | Ioffe, Malkhi, Marsh, Ranchal-Pedrosa, arXiv 2612.06526v1 (3 Dec 2026) | added to paperbin (see end) | all except the reference list |
| DQS | Kniep, Sliwinski, Wattenhofer, arXiv 2607.17700 | `~/paperbin/2026-bft-post-quantum-distributed-quorum-signatures-2607.17700.{pdf,txt}` | all |
| Alpenglow v1.2 | whitepaper, 29 July 2026 | `.../consensus-release/L10-quantumglow/dl/2026-alpenglow-whitepaper-v1.2.txt` | §5.2, §5.4, Lemma 73, §5.7, Tables 13, 14, 24, 25 |
| Dovetail | Centelles, Dao, Thaler, PDF dated 20 Dec 2026 (author page, not yet on ePrint mirror) | added to paperbin | abstract, §1, §1.3, §4.1, §4.3–4.6 statements, §5, §6 |
| Aerie | Centelles, Dao, Badakhshan, Thaler, ePrint 2026/2501 | mirror `2026/2501.pdf` | abstract, §5 common-salt paragraph, §6 |
| DKKW25 | Drake, Khovratovich, Kudinov, Wagner, ePrint 2025/055 | mirror `2025/55.pdf` | abstract, §1, §2.1–2.2, §8 setup and discussion |
| Hypercube | ePrint 2025/889 | mirror | abstract only |
| LeanSig note | ePrint 2025/1332 | mirror | abstract, §1, §6 sizes |
| leanXMSS spec | lean Ethereum, 29 Nov 2026 | `~/paperbin/2026-leanethereum-leanxmss-spec-doc-latest-2026-11-29.txt` | all |
| leanSPHINCS spec | same date | `~/paperbin/2026-leanethereum-leansphincs-spec-doc-latest-2026-11-29.txt` | abstract |
| leanVM README | fetched 13 Aug 2026 | `~/paperbin/grey-github-leanvm-multisig-proving-stack.txt` | all |
| EIP-8530, 8292, 8450 | Ethereum EIPs repo, fetched today | `F-work/dl/eip-*.md` | 8530 all; 8292 motivation and targets; 8450 interface lines |
| Compact certs | Micali, Reyzin, Vlachos, Wahby, Zeldovich, ePrint 2020/1568 | mirror | §I–VI, §VII headline numbers |
| Falcon+LaBRADOR | ePrint 2024/311 | mirror | abstract, Tables 1–2 |
| Chipmunk | ePrint 2023/1820 | mirror | abstract, Tables 5–6 |
| TRaccoon | ePrint 2024/184 | mirror | abstract, §9 Tables 2–3 |
| Olingo | ePrint 2025/1789 | mirror | abstract |
| Forensics | Sheng, Wang, Nayak, Kannan, Viswanath, arXiv 2010.06785v5 | `~/dev/breadstuffs/pdfs/bft-protocol-forensics-2010.06785.pdf` | §1–§7, Thm A.1, Thm B.1, App. D.1 |
| ABC++ | Civit et al., ePrint 2025/1277 | mirror | abstract and §1 |
| Stateless recovery | Mallick, Chebolu, arXiv 2610.07759 | added to paperbin | §1–§5 |
| Sei profile | Lie, Marsh, arXiv 2609.24689v2 | `~/paperbin/2026-lie-marsh-domain-specific-post-quantum-signatures-blockchains-2609.24689.txt` | abstract, Q-requirements, §6 LaBRADOR paragraph, Obs. 7.1 |
| Sibling reports | L10-quantumglow/report.md, L3-accountability/report.md | scratchpad | all |

The two QUASI files in paperbin are the same paper. A whitespace-normalised diff of the two `.txt` files shows only the arXiv stamp line and bracket glyphs [RAN: `diff` of the two texts]. The arXiv copy is v3 of 24 Nov 2026; the ePrint PDF was built 23 Nov 2026 [RAN: `pdfinfo`].

L3-accountability is about a different question (whether colluding share-holders incriminate each other). Nothing below repeats it; where it matters I point to it.

---

## 1. What each scheme does

### 1.1 QUASI (randomized)

**Idea.** n = 3f+1 parties with independent one-time hash-based keys. A statement M is 32 bytes. It is Reed–Solomon encoded to 96 bytes (expansion 3, minimum distance 65). Each party publishes with its key a random set of d codeword positions, and its "qShare" is a WOTS signature over only those d bytes. A "qAttest" is 2f+1 qShares that all agree with the codeword of one claimed M. No dealer, no SNARK, no interaction; combining is concatenation [READ §1, §4.1, §5].

**Theorem.** Theorem 2 (weak-f-unforgeability): if every set of f+1 honest parties covers enough positions that at most 2e stay uncovered (code distance 2e+1), then "in a context where honest parties contribute only on the pre-validated statement M, an adversary controlling at most f parties cannot produce an accepted qAttest for M′ ≠ M, except with the probability of breaking the underlying QUASI-OTS authentication". For random assignments the coverage condition fails with probability ε_assign, bounded in §5.1 by a union bound plus Chernoff [READ §4.2, §5.1]. Assumptions: one-time unforgeability of WOTS (hash preimage and second-preimage resistance), at most f corrupt, one signing call per key, and all honest signers sign the same M.

**The restriction is in the definition.** The signing oracle answers "only on a pre-validated M". The paper says plainly that QUASI "is not designed to withstand" an adversary that can get honest parties to sign two statements: "There exist two distinct statements M, M* whose encodings agree at every position selected by honest party p_h ... the adversary can form a valid qAttest on M by combining qShares from p_h, a set A of f honest parties, and a set B of f corrupt parties; and form another valid qAttest on M* with qShares from p_h, a distinct set A′ of f honest parties, and B" [READ §2, Remarks]. So with exactly f corrupt parties and honest parties split between two values, two conflicting attestations exist. Consequence in §4 below.

**Numbers.** Table 2 [READ §6]: parties needed for ε_assign ≤ 2^−128, fully adaptive adversary: d=2 needs n ≥ 862, d=3 n ≥ 310, d=5 n ≥ 127, d=10 n ≥ 52, d=21 n ≥ 22. Semi-adaptive (corrupt set fixed before positions are published): d=1 at n ≥ 3817, d=2 at n ≥ 484. There is no implementation and no timing in the paper; "A practical implementation would provide end-to-end measurements" is listed as future work [READ §8]. Key management is declared "orthogonal ... and outside the scope" [READ §1, §2].

### 1.2 Deterministic QUASI

**Idea.** Same primitive, fixed public position assignments, so no failure probability. Three constructions [READ §4, §6]:
- Striped (n < 94): split M into ⌈32/(f+1)⌉ stripes, encode each to n bytes, party j signs byte j of each stripe. n=70: d=2. n=31: d=3. n=16: d=6. n=10: d=8 (Table 2).
- Cohort (n ≥ 94): one 187-byte codeword, parties in K = ⌊n/94⌋ cohorts, each party signs exactly one byte, each byte has at most K signers. d = 1 for every n ≥ 94.
- Short codeword (§6): 34–42 byte codeword, each party signs about a third of it (d = 12–14); cheaper encoding, larger shares.

For d = 1 the one-time signature is two hash chains of length 255 (value v on one chain, 255−v on the other); the share is two hash values and verification costs exactly 255 hash calls. For d = 2 it is three hash values and 1,020 chain steps in total [READ §3].

**Theorem.** Theorem 4/5: the striped and cohort constructions are weakly f-unforgeable, "in a context where honest parties contribute only on the pre-validated statement M", with no assignment-failure term [READ §5]. Lemma 10 gives a lower bound on d for a given number of parity symbols [READ §6.5].

**Numbers.** Only symbol counts; again no implementation, no timings, and "Serialization overhead, including authentication checksums and metadata, is outside the scope" [READ §1]. The discussion admits: "Presently, what erodes QUASI's savings is the per-signature Merkle authentication path (log2 tree hashes per qShare, which can outweigh a 2–3 hash QOTS share) together with key-generation/state overhead" [READ §9].

**Accountability is treated, and it is weak** [READ §7]: "If two valid qAttests on M ≠ M′ appear for the same context, overlapping signers whose assigned bytes differ can be held accountable, but those whose bytes match are indistinguishable from honest share replay ... forging still requires f + 1 corruptions, yet only one is provably exposed at n = 3f + 1, versus f + 1 with full signatures." Balanced layouts raise the count: 9 at n=70, d=2; 32 at n=284, d=1; 17 at n=94 with d=2; 7 at n=243 (short codeword). And: "an honest party's qShare can appear in two conflicting attestations. Before penalizing the signer, the protocol should require evidence that the signer authenticated different byte strings in the same signing context" [READ §9].

### 1.3 DQS (Anza) and Quantumglow's Ax signatures

**Idea.** No aggregate object at all. Every vote is an ordinary single-signer signature, broadcast to everyone. A node that sees a quorum of votes records a local "weak certificate" and broadcasts a signed "approval"; more than f approvals also create a weak certificate; more than 2f+c approvals create a "strong certificate" (Bracha-style). Certificates are local events, not messages [READ DQS §4.1, Defs 4–7].

**Theorem.** Theorem 1: under partial synchrony with Byzantine weight f and crash weight c, 3f + 2c < 1, the protocol gives weak-cert safety (some correct node really observed the vote quorum, Lemma 1), strong-cert liveness (Lemma 2), consistency within 2Δ (Lemma 3), and O(1) message size with O(n²) messages per certificate (Lemma 4). Assumption on cryptography: only an unforgeable signature scheme [READ DQS §4.2].

**Numbers** (Apple M4 Max, "optimized implementation") [READ DQS Table 5; Alpenglow v1.2 Table 13]: WOTS-TS at 192-bit security, 24-byte public key.

| w | T | signature | sign | verify |
|---|---|---|---|---|
| 16 | 360 | 1,168 B | 6.7 µs | 6.0 µs |
| 32 | 604 | 952 B | 11.5 µs | 9.4 µs |
| 32 | 781 | 952 B | 202 µs | 7.5 µs |
| 256 | 3,060 | 592 B | 55.7 µs | 44.3 µs |
| 256 | 3,931 | 592 B | 303 µs | 36.6 µs |

Quantumglow picks w = 32, T = 781: "verifying n = 1,000 signatures only costs 7.5 ms on a single core" [READ v1.2 §5.2]. Wire sizes: notar vote 1,036 B (952 signature + 8 slot + 32 hash + 16 MAC + 28 headers), final/skip vote 76 B (24-byte reveal) [READ v1.2 Table 24]. Latency cost in simulation on Solana's ~750-node stake distribution: median finalization 130 ms → 140 ms [READ DQS §6, Fig. 7].

**Restrictions.** One-time keys: each validator has, per slot, 9 full OTS keys and 4 hash commitments, one per message type and occurrence (Table 14); L = 18,000 slots per epoch; all (9+4)·L public keys (5.36 MB) are sent to every other validator before the epoch and their Merkle root pk_ve is committed on chain [READ v1.2 §5.2, Fig. 15]. "0-bit" votes (skip, final) are a 24-byte preimage reveal and carry no message beyond (type, slot). A transferable certificate is the O(n) bundle of votes (Lemma 73); an external proof needs each OTS public key and its 19-level Merkle path [READ v1.2 §5.7].

### 1.4 Dovetail (and its sibling Aerie)

Dovetail is not a consensus paper. It is "a lattice-based SNARK for aggregating ML-DSA signatures at all three security levels" [READ abstract], from a16z research; the PDF is dated 20 December 2026.

**Idea.** One proof that N FIPS 204 signatures verify, for N a power of two from 256 to 65,536. The statement is the ordered list of (public key, message) records; "Each signature in a batch keeps its own public key and message" and the aggregate "publishes no per-signature data" [READ §1.1; README excerpt]. It commits all witness bits once under the Akita lattice commitment and proves SHAKE over a binary field and the mod-q arithmetic over prime fields against the same bits.

**Theorem.** Theorem 4.7/4.10: knowledge soundness "in the classical random-oracle model under Module-SIS", application error below 2^−118.9 for all 27 configurations plus Q·2^−128 for Q oracle queries. Theorem 4.9: chosen-key aggregate unforgeability (no proof of possession needed) reduces to SUF-CMA of ML-DSA plus the knowledge error [READ §4.3–4.5, Table 5]. Not proved in the QROM. §4.6 discusses the November 2026 manuscript giving quasi-polynomial quantum algorithms for low-rank module lattices over power-of-two cyclotomics: Dovetail's matrices "satisfy these hypotheses"; no concrete running time follows; some instances are rank 1 [READ §4.6].

**Numbers** (Apple M5 Max, 18 prover threads, 1 verifier thread, medians of 24 warm runs) [READ Table 6]:

| Signatures | Scheme | Proof | Prove | Verify | Native verify of all sigs |
|---|---|---|---|---|---|
| 256 | ML-DSA-44 | 106,269 B | 0.165 s | 23.6 ms | 2.6 ms |
| 512 | ML-DSA-44 | 107,840 B | 0.205 s | 19.1 ms | 5.3 ms |
| 1,024 | ML-DSA-44 | 108,085 B | 0.214 s | 24.7 ms | 10.6 ms |
| 256 | ML-DSA-65 | 107,461 B | 0.213 s | 35.6 ms | 4.7 ms |
| 1,024 | ML-DSA-65 | 109,261 B | 0.252 s | 36.7 ms | 19.5 ms |

Below 8,192 signatures, checking the proof is slower than checking the signatures [READ §5.1]. With repeated keys (a fixed validator set) verification is faster than these distinct-key figures [READ §5.3]. Combining two aggregates needs recursion, which is future work [READ §6].

**Aerie** is the same group's Falcon aggregator (ePrint 2026/2501). Falcon-512, Apple M4 Max, 16 threads [READ Aerie Table 2]: 1K signatures: prove 0.13 s, verify 5.5 ms on one thread, proof 61.8 KiB with one common salt or 101.8 KiB with a 40-byte salt per signature. 32K signatures: 0.65 s, 53.6 ms, 66.4 KiB / 1,346 KiB. Knowledge soundness in the classical ROM. The common-salt mode rests on an extra assumption (Assumption C.8: a fixed-target Falcon signer is unforgeable) and requires that the signer "never sample twice for one complete key–salt–message input" [READ Aerie §5 "Common Salts", §6.2].

### 1.5 Can a vote be equivocated on, and is equivocation self-incriminating?

| Vote format | Can the key sign two statements for one slot? | What the second signature produces |
|---|---|---|
| ML-DSA / Falcon signature (also under Dovetail, Aerie) | yes, freely | Two signatures under one key on conflicting messages: transferable evidence. No key leak. [INFERRED from EUF-CMA] |
| Ax / leanXMSS one-time key bound to (slot, message type) | yes | Transferable evidence (two valid signatures at one leaf) **and** partial key compromise: "Reusing a leaf for two different messages lets anyone forge signatures at that leaf" [READ EIP-8530, Leaf Reuse]; "their two codewords would reveal every chain at the smaller of their two positions" [READ leanXMSS spec §5]. Alpenglow states the mapping directly: "if a node makes sure they don't equivocate, they also never reuse an OTS key" [READ v1.2 §5.2]. |
| Ax 0-bit reveal (skip / final for a slot) | there is nothing to equivocate on within one key; casting both skip and final uses two different commitments | Each reveal is transferable evidence of that vote; nothing else leaks; repeating a reveal is harmless [READ v1.2 §5.2; L10 §2a] |
| QUASI / Det-QUASI qShare | yes | Only if the assigned bytes of the two codewords differ: then two WOTS signatures on different words under one key, which is evidence. If the bytes agree, the same share serves both statements and proves nothing [READ Det-QUASI §7, §9] |
| Threshold signature share (TRaccoon) | n/a | Contributions are authenticated with pairwise MACs [READ TRaccoon §9], so a partial signature is not transferable evidence [INFERRED] |

---

## 2. Table of candidate certificates at n = 100, 300, 1000

Threshold 2f+1 with f = ⌊(n−1)/3⌋: 67, 199, 667 signers. "KB" = 1000 bytes, "KiB" = 1024. Entries marked ◆ are my arithmetic from the papers' per-item figures (script output kept in the session; formulas given). Everything else is a figure the paper reports. Hardware differs between rows; it is named in each row.

| # | Construction | Cert bytes n=100 / 300 / 1000 | Per-vote bytes on the wire | Sign | Aggregate | Verify cert | Assumptions | State | Names its signers? |
|---|---|---|---|---|---|---|---|---|---|
| 1 | List of ML-DSA-65 (ember's earlier systems) | ◆ 222 KB / 659 KB / 2.21 MB (3,309 B × q) | 3,309 B | not looked up | none | ◆ 1.2 / 3.5 / 11.7 ms at 17.6 µs each (Dovetail Table 6 native column, M5 Max, one thread) | Module-LWE/SIS, (Q)ROM | stateless | yes, each signature |
| 2 | List of Falcon-512 | ◆ 45 / 133 / 444 KB | 666 B | 96 µs (Aerie §6.3, M4 Max) | none | ◆ 1.1 / 3.1 / 10.5 ms at 15.8 µs | NTRU-SIS, ROM; floating-point sampler hazard (DQS Table 2 "Sign. Risk: High") | stateless | yes |
| 3 | List of WOTS-TS, keys pre-exchanged (Ax, w=32, T=781) | ◆ 64 / 190 / 635 KB in-protocol; ◆ 96 / 285 / 955 KB for an outside verifier (+24 B key +19×24 B path each) | 952 B (1,036 B packet) | 202 µs | none | ◆ 0.5 / 1.5 / 5.0 ms at 7.5 µs (M4 Max) | hash only (192-bit) | one-time key per (slot, type, occurrence); 5.36 MB of public keys per validator per 18,000-slot epoch | yes |
| 4 | Same, w=256 | ◆ 40 / 118 / 395 KB | 592 B | 303 µs | none | ◆ 2.5 / 7.3 / 24 ms at 36.6 µs | hash only | as row 3 | yes |
| 5 | Bundle of 0-bit reveals (statement fixed in advance, e.g. "final(slot)") | ◆ 1.6 / 4.8 / 16 KB (24 B × q) | 24 B (76 B packet) | one hash at key generation | none | q hashes | hash only | one commitment per (slot, type); re-reveal is harmless | yes. Cannot name a digest. |
| 6 | List of leanXMSS (Keccak, 128-bit) | ◆ 161 / 478 KB / 1.60 MB | 2,404 B | ≈ 2^20 Keccak permutations of grinding per signature (spec §5) | none | ◆ 12k / 37k / 124k Keccak permutations (186 each) | hash only; ROM proof in Lean, 127-bit classical | 2^32 leaves per key; leaf derived from slot and message type | yes |
| 7 | leanXMSS / leanSig votes + leanVM proof | ~185 KiB (125 sigs), ~194 KiB (250), ~206 KiB (500), ~227 KiB (1000) [READ EIP-8292]; 204.4 KiB for 1,300 [READ, snippet of current README] | 1.17 KiB (Poseidon instance) to 2,404 B (Keccak instance) | as row 6 | 1,000 sigs: 2.6 s on 16 cores, 3.7 s on 8, 11 s on 2 [READ EIP-8292]; 1,300 sigs in 0.382 s, M4 Max [READ, snippet]; 900 in 0.51 s, M4 Max [READ Aerie §6.3] | 5.2 ms [READ, snippet]; 5.9–6.5 ms for recursive proofs [READ Aerie §6.3] | hash only for signatures; SNARK soundness of WHIR + SuperSpartan + LogUp in the ROM, "roughly 124-bit classical and 62-bit quantum" [READ EIP-8292] | as row 6 | yes, if the signer bitfield and messages are public inputs (Ethereum's design) |
| 8 | Falcon-512 votes + Aerie proof | 1K batch: 61.8 KiB (common salt) or 101.8 KiB (salt per signature). ◆ For q real signers in a 1K batch with per-signature salts: about 64 / 70 / 88 KiB (61.8 KiB + 40 B × q); I did not check how Aerie pads a short batch | 666 B | 96 µs | 0.13 s for 1K (M4 Max, 16 threads) | 5.5 ms for 1K, one thread | Module-SIS + Falcon, classical ROM; common salt needs Assumption C.8 | stateless | yes, ordered keys and messages are the public statement |
| 9 | ML-DSA votes + Dovetail proof | 106.3 KB (≤256 sigs), 107.8 KB (512), 108.1 KB (1,024) for ML-DSA-44; 107.5 / 109.0 / 109.3 KB for ML-DSA-65 | 2,420 B or 3,309 B | not looked up | 0.165–0.25 s (M5 Max, 18 threads) | 19–37 ms, one thread, distinct keys | Module-SIS + ML-DSA, classical ROM; some rank-1 instances | stateless | yes |
| 10 | Falcon-512 + LaBRADOR (2024/311) | 93 kB for 500, 120 kB for 1,000 with salts; 73 / 80 kB synchronized, without salts (Table 1) | 666 B | — | not measured in that paper; DQS Table 3 quotes "≈ 500 ms" at n ≈ 1,000 for Falcon512+LaZer and "≈ 70 KB" | "≈ 250 ms" (DQS Table 3) | Module-SIS, ROM, 121 bits; Dovetail §1.3 cites LEASH (ePrint 2026/2898) as reporting "errors in LaBRADOR's parameter selection and in its extraction bounds" | stateless or synchronized | yes |
| 11 | Chipmunk synchronized multi-signature (2023/1820) | 118 KB for 1,024 signers; 136 KB for 8,192 (Table 5) | 32 KB per individual signature | 0.4 ms | 0.57 s for 1,024 (AMD 5900X, 24 threads) | 7.7 ms | Ring-SIS, ROM, 112 bits | synchronized, bounded number of time steps (key generation 32 s for 2^21 steps) | yes (signer set is an input) |
| 12 | Threshold Raccoon (2024/184); Olingo (2025/1789) | 12.7 KiB, independent of n, T ≤ 1,024 (TRaccoon Table 2). Olingo: 11.3 KB, with DKG and identifiable abort | 40.8 KiB of interaction per signer over 3 rounds (TRaccoon); 852 KB or optimistically 76 KB (Olingo) | 3 rounds; at T=1,024 about 256 ms per signer of single-core work ◆ (Table 3 cycle counts ÷ 2.1 GHz) | combine 5.5 ms ◆ | 0.23 ms | MLWE/MSIS, ROM | stateful sessions (session IDs must not repeat); trusted dealer (TRaccoon) or DKG (Olingo); at most 2^60 signatures | no |
| 13 | QUASI attestation, d=1 (Det-QUASI cohort, n ≥ 94) | ◆ 2.2 / 6.4 / 21.5 KB at 128-bit hashes; 3.2 / 9.6 / 32 KB at 192-bit (2 hash values × q + bitmap), when the verifier already holds every one-time key. ◆ With a 15-level path to a registered root per share: 20 / 61 / 203 KB (128-bit) | 32 B or 48 B | ≤ 255 hashes; key generation 510 | concatenate | ◆ 17k / 51k / 170k hashes (255 per share) | hash only; **weak-f-unforgeability: all honest signers must sign one statement per context** | one-time key per context | signer set yes; equivocation only partly (§4) |
| 14 | Compact certificate (2020/1568) over ML-DSA-65 | ◆ ~330 / ~550 / ~690 KB (128 reveals, proving > 1/3 of weight signed when 2/3 did) | underlying signature | underlying | Merkle tree over signatures; 6 s for 10^6 attestors in the paper | 128 signature checks | signature scheme + ROM (Theorem 1) | as the signature | only the ~57–117 revealed signers |

Reading the table:

- For 100 to 1000 validators the SNARK-style aggregates are **constant-ish objects of 60–230 KiB**; plain lists cross that size only above a few hundred signers. At n = 100 a list of Falcon (45 KB) or of WOTS-TS at w=256 (40 KB) is smaller than every SNARK aggregate, a WOTS-TS list at w=32 (64 KB) equals the smallest one (Aerie with a common salt, 61.8 KiB), and a list of ML-DSA-65 (222 KB) is about the size of a leanVM proof [INFERRED from rows 1–9]. DQS makes the same observation about lattice multi-signatures at n ≈ 1,000 [READ DQS §3].
- Compact certificates need a fixed number of reveals (128 at a 2:1 weight gap) regardless of n, so below about a thousand signers they reveal most of the signer set and cost more than the list once keys and Merkle paths are included. The paper's own evaluation says so for small sets: "With 100 attestors, the naïve certificate is 5 KBytes, and the compact certificate is 7.5–12 KBytes ... compact certificates do not provide any savings when the number of attestors is" small [READ §VII]. They pay off at 10^4–10^6 attestors (120–650 kB at one million).
- The only sub-20 KB objects are rows 5, 12 and 13, and each gives something up: row 5 cannot name a digest, row 12 is interactive, needs a dealer or DKG and hides signers, row 13 has the weak unforgeability notion.

---

## 3. Compact certificates in more detail (Micali et al.)

- **Construction** [READ §IV]. The prover builds a Merkle tree over the list of collected signatures, each leaf carrying the running sum L of signer weight. It hashes the root (with M, the proven weight and the attestor commitment) to get numReveals pseudo-random "coins" in [0, signedWeight); each coin selects the signer whose weight interval contains it. The certificate is the root, signedWeight, and for each selected signer: the signature, its Merkle path, the public key and weight, and a vector-commitment proof against the verifier's commitment to the attestor list. The verifier holds only that commitment.
- **What it proves** [READ §III Def. 2, §V Theorem 1]. Proof of knowledge of signatures by attestors of total weight > provenWeight, with knowledge error e < Q·(provenWeight/signedWeight)^numReveals + Q²/2^(λ+1) + Insec_com(t), in the random-oracle model, Q = number of oracle queries.
- **The gap** [READ §IV-A Eq. (1), §V-B]. numReveals = ⌈(k+q) / log2(signedWeight/provenWeight)⌉, with k+q = 128 for 128-bit security. The certificate proves a weight strictly below what was actually collected; the closer the two, the more reveals. Proving "more than 1/3 signed" from a 2/3 quorum takes 128 reveals; proving "more than 2/3" when everyone signed takes ⌈128/log2 1.5⌉ = 219 ◆.
- **Two uses** [READ §VI]. (a) "at least one honest attestor": provenWeight = f_A. (b) "incontrovertible" (a majority of honest weight signed): provenWeight = (1+f_A)/2; at f_A = 30% this already needs 206–331 reveals with 0–15% of attestations missing (Fig. 3), and is impossible ("—") past small absence rates.
- **Any signature scheme.** The relation is a general NP relation; signatures are "just a special case" [READ §I]; contrast with multi-signatures: "compact certificates ... work with any underlying signature scheme" [READ §I-C]. The paper's implementation uses Ed25519. That Algorand's deployed state proofs use Falcon keys is my recollection, not checked in this lane [INFERRED from memory].
- **Signers.** Only revealed signers are identified. The Merkle root commits to the full signature list, so a cooperative prover could open more leaves later, but nothing forces it to [INFERRED].

---

## 4. Accountability

### 4.1 BFT Protocol Forensics: definitions and results

- **Setting** [READ §3]. n = 3t+1 replicas, protocol safe for f ≤ t actual faults. Study f > t. A client "observes the existence of outputs for two conflicting (unequal) values", may send them to all replicas, collects replies, and builds an "irrefutable proof" that "any party (not necessarily in the BFT system)" accepts "without any assumption on the number of honest replicas".
- **Definition 3.2, (m, k, d)-forensic support**: "If t < f ≤ m and two honest replicas output conflicting values, then using the transcripts of all messages received from k honest replicas during the protocol, a client can provide an irrefutable proof of culpability of at least d Byzantine replicas."
- **Signature assumption** [READ §3 "Other assumptions"]: "Some protocols, e.g., HotStuff, VABA, use threshold signatures. For forensic purposes, we assume multi-signatures instead (possibly worsening the communication complexity in the process)." A QC is (σ_agg, ε) with ε a bitmap of signers; culprits are computed as bitmap intersections.
- **Results** [READ Table 2 and the theorems]:

| Protocol | m | k | d | Theorem |
|---|---|---|---|---|
| PBFT-PK (all messages signed) | 2t | 1 | t+1 | 4.1 |
| HotStuff-view (Prepare carries the view of highQC) | 2t | 1 | t+1 | 5.1 |
| HotStuff-hash (Prepare carries Hash(highQC)) | 2t | t+1 | t+1 | 5.2 |
| HotStuff-null (no extra field) | t+1 | 2t | at most 1 | 5.3 |
| VABA (asynchronous) | 2t | 1 | t+1 | A.1 |
| LibraBFT (chained; votes carry Hash(block incl. highQC)) | n−2 | 1 | t+1 | 7.1 |
| PBFT-MAC (votes MAC-authenticated) | t+1 | 2t | 0 | 4.2 |
| Algorand BA* | t+1 | 2t | 0 | 6.1 |
| any protocol with n = 2t+1 (synchronous) | n−t | n−f | at most n−2t | B.1 |

- **Can a client decide with only the two conflicting certificates?** Only when both decisions are in the same view: "Client can obtain the culpability proof based on two commitQC. No additional communication is needed in this case (k = 0)" [READ proof of Thm 4.1, case e = e′]. Across views the two commit certificates do not suffice. For PBFT the client also needs the NewView message of the first view in which a higher conflicting lock formed, with its status certificate M of 2t+1 signed locks; one honest witness holds it (k = 1). For HotStuff-view it needs a prepareQC "formed between e and e′, whose value is different from v and whose e_qc ≤ e". For HotStuff-hash it needs t+1 honest transcripts to find the NewView that the hash points to. For HotStuff-null no proof exists for more than one culprit.
- **Main message**: forensic support "depends heavily on minor implementation details that do not affect the protocol's security or complexity" [READ abstract]: one extra field in a vote changes d from 1 to t+1.
- **Why m ≤ 2t**: with more than 2t Byzantine replicas they form quorums alone and no honest replica holds the intermediate certificate [READ §7]. LibraBFT escapes because a voter cannot vote without the block, which contains the QC, so any honest replica's chain is the witness.
- **Framing an honest replica, Appendix D.1** [READ]. With HotStuff's original voting rule (vote if LOCK.e < highQC.e, or LOCK.v = v), an honest replica R: locks (v, i) and its Commit is in qc1; in view i+1 it locks (v′, i+1); in view i+2 a leader proposes v′ with a stale highQC from view i−1 and R votes, because LOCK.v = v′. That Prepare carries e_qc = i−1 and lands in qc2. The forensic algorithm, given qc1 (for v at view i) and qc2 (for v′ with e_qc = i−1 ≤ i), blames the intersection, which contains R. R followed the protocol. The fix is a voting-rule change (require LOCK.e = highQC.e when the value equals the lock), "which prevents them from the attack". Lesson: an evidence predicate is only sound against the exact voting rule; a judge that reads "vote in a higher view with a stale justification" as guilt must know that honest validators can never emit that pattern.
- **Stateless recovery adds a second way to implicate an honest node** [READ Mallick–Chebolu Thm 5.1, Cor. 5.5, §3]. If a correct replica loses its vote record but keeps its key, it may sign a conflicting vote. With n = 3f+1, q = 2f+1, exactly f Byzantine and one such recovery, two conflicting certificates can form, and their overlap is exactly the f Byzantine replicas plus the recovered honest one. A judge intersecting signer sets names it. The paper's remedy: "durable vote records written before signature release".

### 4.2 Forensics for DAG and Simplex/Alpenglow-style protocols

I found no paper that states an (m, k, d) result for a DAG protocol (Narwhal/Bullshark, Mysticeti, Cadence) or for Simplex or Alpenglow. Three Kagi queries (DAG forensics; Simplex accountability; Alpenglow accountable safety) returned the Sheng et al. line, Neu–Tas–Tse accountable safety, ABC/ABC++, "Accountable Liveness" (arXiv 2504.12218), "Optimal Multilevel Slashing" (arXiv 2405.08135), and no DAG- or Simplex-specific analysis [RAN: `research.py kagi`, three queries; results read as snippets]. Related, read only in part:

- Sheng et al., "Player-Replaceability and Forensic Support" (ePrint 2022/1513): a protocol with ((1−ε)2n/3, 2, ⌈λ/3⌉)-forensic support using "transition certificates" [READ abstract; Theorem 1 as a search snippet].
- ABC++ (ePrint 2025/1277) [READ abstract, §1]: a generic wrapper around any Byzantine agreement or reliable broadcast. Its "ratifier" adds "1 round of overhead for decision and forensic support" and "forces the adversary, if it wishes to cause disagreement, to equivocate at a single, well-defined round, independent of the compiled protocol. The resulting evidence is just a compact multi-signature plus a 'proof-of-eligibility'". It distinguishes forensic support (correct processes collectively hold the pieces) from accountability (every correct process ends with the proof).
- Alpenglow v1.2 has equivocation proofs for leaders (Corollary 56, Lemma 57) and says slashing is possible for double block commitments [READ, grep of §5.3 headings only]. I did not find a culprit-count theorem in it.

What I can say for a DAG protocol, as inference only [INFERRED]: in an uncertified-DAG protocol each validator signs one block per round and "votes" are the parent references of its next block. A block cannot both reference and not reference a proposal, so two honest validators reaching conflicting direct decisions on a leader slot need two quorums of round-(r+1) blocks that intersect in validators with two different blocks in one round. That is same-round equivocation, the easy case of Theorem 4.1, and the evidence is the two signed block headers per culprit. The judge needs the block headers of both quorums, not a pair of compact objects, and indirect-decision rules would need their own analysis. Nobody has published this; it should be proved before pqois relies on it.

### 4.3 What each certificate type gives a judge who holds two conflicting certificates

| Certificate type | f+1 culprits from the two certificates alone? | If not, what must be retained and revealed |
|---|---|---|
| List of signatures with signer identities | Yes for same-round conflicts (intersection of signer sets; each culprit's two signatures are the proof) [READ Forensics Thm 4.1 case e = e′]. Cross-view conflicts need the protocol's lock-justification object as well (§4.1). | — |
| SNARK aggregate whose public statement lists every signer and message (leanVM as Ethereum uses it, Aerie, Dovetail) | Yes, computationally: the two accepted proofs name the signers, and knowledge soundness plus unforgeability of the signature say each named key signed. Ethereum's draft does exactly this: "attester slashings carry a proof for each of their attestations in place of a signature" [READ EIP-8530]. The Sei paper states it as a rule: "two accepted aggregate proofs over conflicting messages constitute slashing evidence under the soundness theorem, but if the chain needs small per validator slashing evidence the aggregate must provide local openings or the system must retain component signatures for the slashing window" [READ arXiv 2609.24689 §6]. | The judge must accept the SNARK's soundness assumption (for leanVM: hash-based, ~124-bit classical today; for Aerie/Dovetail: Module-SIS in the classical ROM). To convict one validator without shipping a 100–230 KiB proof, keep the individual signature. |
| Compact certificate | No. Each certificate reveals a random weighted sample (≤ 128–219 signers). The two samples need not intersect in f+1, or at all [INFERRED from §IV]. | The full signature lists behind both Merkle roots. Whoever built a certificate must keep them; a malicious builder will not. |
| Threshold signature (TRaccoon, Olingo) | No. The signature is one Raccoon signature under the group key and does not show which shares were used [READ TRaccoon abstract; DQS Table 1 "attribution: not generally"]. The forensics paper replaces threshold signatures by multi-signatures for this reason. | Signed partial contributions. TRaccoon authenticates them with pairwise MACs, which the PBFT-MAC impossibility (Thm 4.2) says cannot convince a third party [INFERRED]. Olingo's identifiable abort identifies a party that breaks signing, not a party that helped sign two messages [READ Olingo abstract; the distinction is INFERRED]. |
| QUASI / Det-QUASI attestation | No. Only overlapping signers whose assigned bytes differ are exposed: worst case 1, with balanced layouts 9 (n=70, d=2), 32 (n=284, d=1), 17 (n=94, d=2) [READ Det-QUASI §7]. Shares with matching bytes are "indistinguishable from honest share replay". | A full signature per validator on the statement, kept by the validators or the aggregator. Or raise d (d=2 doubles share size). |
| DQS / Quantumglow (no certificate object) | There is nothing to hold. A weak certificate can come from more than f approvals, and two sets of > f approvals need not intersect [INFERRED from DQS Def. 6]. | The vote bundle held by a correct node that saw the quorum directly. Lemma 1 guarantees one exists only while Byzantine weight ≤ f; Lemma 73 makes the bundle transferable at O(n) size [READ]. In Quantumglow, finalization events come only from votes (no approval for final or fast-final, v1.2 Def. 60), so a finalizing node holds the votes itself [READ v1.2 §5.4; the forensic consequence is INFERRED and unproven]. |

### 4.4 The cheapest design that keeps full forensic support with post-quantum signatures [INFERRED from the facts above]

1. Every vote that a safety argument counts is an individual signature under a key bound to (validator, round, vote type), over a message that includes the round, the digest, and whatever justification field the voting rule checks (the HotStuff-view lesson: carry the field, not its hash, unless the preimage is guaranteed available as in LibraBFT).
2. Design the decision so that disagreement requires same-round double-signing at one well-defined step (the ABC++ ratifier idea; the DAG structure gives this for direct decisions). Then two signer-identified certificates for that step are a complete proof with k = 0.
3. Compress for transport and for light clients with something that keeps the signer list and messages public (a list at n ≈ 100; a SNARK aggregate above that). Do not use a threshold signature, a compact certificate or a QUASI attestation as the only record of a counted vote.
4. Validators (or archivers) retain individual vote signatures for the unbonding window, so one culprit can be convicted with a ~1–3 KB object.
5. Votes are written to durable storage before release (Mallick–Chebolu), because with one-time keys an honest restart that re-signs is indistinguishable from equivocation.

Cost of the hash-only version of this at Quantumglow's parameters: 952 B per counted vote, 7.5 µs to verify, 24 B of pre-registered key per vote [READ v1.2 Table 13].

---

## 5. Can a vote carry a per-validator payload bound to the vote? (pqois: a release share bound to (round, digest))

- **Individually signed votes (rows 1–6): yes, at the cost of the payload bytes only.** The signature is over a hash of the message, so adding share_j (or H(share_j)) to the signed message adds no signature bytes [INFERRED]. One caveat from DQS: for WOTS "the signature size is linear in the message length, hash-then-sign only makes sense once the message is longer than the hash" [READ DQS §5]; a vote that already signs a 32-byte digest loses nothing by hashing the payload in.
- **SNARK aggregates (rows 7–9): yes, but the payloads are not compressed.** Dovetail and Aerie prove one signature per (public key, message) record and each record has its own message [READ Dovetail §4.1; Aerie §6.2 "ordered public keys, and messages"]. So validator j can sign M_j = (round, digest, H(share_j)), and the aggregate proves all of them; the verifier must be given every M_j, i.e. 32 B of payload commitment per signer travels with the certificate. leanVM has a "single-message / multi-message dispatch" [READ leanVM README TODO], and EIP-8292 reports sizes for the "single-message aggregate" and caps a block proof at 8 distinct messages [READ EIP-8292]; per-validator distinct messages are the unfavourable case there and I found no measurement for it.
- **A light-client certificate does not need the shares.** It can prove signatures on the common part and drop the payloads, if the vote is structured as a signature over H(common ∥ H(payload)) and the proof treats H(payload) as a per-signer public or hidden input [INFERRED].
- **QUASI: no.** All parties authenticate bytes of one common codeword. A per-validator payload would need its own full signature, which removes the saving [INFERRED from §4.1 of QUASI].
- **Threshold signatures: no.** There is no per-signer object in the output.
- **0-bit reveals: only if the payload is the preimage.** A value committed before the epoch can be released by revealing it. A release share that depends only on the round (not the digest) could itself be the revealed preimage: its hash, registered in advance, authenticates it with no signature at all. L10 §2a makes the same observation for skip/final votes. A share that must be bound to a digest unknown in advance cannot be handled this way; it needs a real signature over (round, digest, share) [INFERRED].

---

## 6. Key management forced by hash-based votes

- **Ax (Quantumglow)** [READ v1.2 §5.2, Fig. 15, Table 14]. Per validator and epoch: a Merkle tree over L = 18,000 slots × 13 leaves (9 WOTS keys + 4 commitments), 19 levels, root pk_ve "committed on chain before epoch e starts". All 5.36 MB of leaf public keys are sent to every other validator before the epoch, so in-protocol signatures omit Merkle paths ("total cost of k + K only"). Each leaf is tied to one (slot, message type, occurrence). Reuse is equivocation by construction. The whitepaper does not discuss crash and restart of a signer in §5 (the word "restart" appears only in the node-rejoin text of §3–4) [RAN: grep].
- **Ethereum (EIP-8530 / 8450, leanXMSS)** [READ]. One key = 2^32 leaves in two layers of height-16 trees; 32-byte public key registered in the beacon state through a key registry, with a proof of possession signed at leaf 0 and a minimum key-change delay. "Most messages use a leaf derived from their slot and type. Attestations use a leaf derived from their target epoch." Ranges are reserved for builder bids and for messages with no natural slot. The stated hazard: "Reusing a leaf for two different messages lets anyone forge signatures at that leaf. Running a key on multiple machines, or restoring a key without its slashing protection history, is therefore more dangerous than with BLS." Some protocol behaviour "becomes a signing constraint" (a proposer cannot sign preferences for one slot under two dependent roots). leanXMSS signing is deterministic, so re-signing the same message at the same leaf returns the same signature; EIP-8450's interface nevertheless treats that as reuse because it does not assume determinism [READ leanXMSS spec §6; EIP-8450 "Stateful signatures"]. The signer builds each 2^16-leaf bottom tree when first signing in it (about 2^24 Keccak permutations) and grinds about 2^20 trials per signature [READ spec §5].
- **QUASI** leaves it open and notes that Merkle paths per share can outweigh the share [READ Det-QUASI §9].
- **Crash and restart.** State loss with a retained key leads to a second signature in the same slot. With an ordinary signature that is an equivocation that may break safety at f Byzantine plus one recovery [READ Mallick–Chebolu]. With a one-time key it is also a leaf reuse: evidence against the honest node and a forgeable leaf. What must survive a crash is exactly the slashing-protection record: for each (slot, type), the message signed. Deterministic signing makes "sign the same thing again" safe; the record is needed to refuse a different message [INFERRED from the leanXMSS and EIP text].
- **Stateless hash-based alternative.** leanSPHINCS: 7,740 B signature, 515 Keccak permutations to verify, 2^30 signatures per key [READ spec abstract]. SLH-DSA-128: 7.9 KB, "Verify: Slow" [READ DQS Table 2]. EIP-8530: versus the stateless option "XMSS signatures are about a third of the size and about three times faster to prove in a STARK" [READ]. Kudinov–Nick (ePrint 2025/2203, in paperbin) study reduced-lifetime SPHINCS variants; I read only its abstract.
- **Threshold hash-based keys** need a dealer or MPC: leanXMSS §8 estimates 182 MB of public data and about 55 GB of MPC traffic per operator per 2^16-slot bottom tree [READ]. Det-QUASI cites Kondi–Kumar (ePrint 2026/2194) as proving that XMSS, SLH-DSA "and even two-party Winternitz signing, cannot be threshold-signed with only black-box access to the hash function" [READ Det-QUASI §8.1; the cited paper itself is not local, see WANTED].

---

## 7. A finding of my own that needs checking: QUASI shares are cheap to "inherit" when honest votes split [INFERRED, my arithmetic]

The paper's §2 remark gives the attack shape. The cost in the d = 1 cohort layout:

- An honest party's share on M is valid for any M′ whose codeword has the same byte at that party's coordinate. For a fresh digest M′ this holds with probability 1/256 per coordinate.
- At n = 1000 (K = 10 cohorts, 187 coordinates, about 5 parties per coordinate), an adversary who can choose M′ (a leader grinding a second block) needs about 256^c work to match c chosen coordinates, and matching at least 11 of 187 coordinates has probability about 3·10^−10 (binomial tail), i.e. about 2^31–2^32 candidate digests, and moves on the order of 20 honest shares (334 honest M-voters over 187 coordinates, about 1.8 per coordinate) from the M side to the M′ side. With no grinding at all, a second digest matches at least one coordinate with probability 1 − (255/256)^187 ≈ 52% [RAN: python, binomial with p = 1/256].
- The paper's own extreme: with exactly f corrupt and the honest parties split f+1 / f, one inherited share is enough for two conflicting attestations.

So a QUASI attestation is sound only for statements on which honest validators cannot split, such as "digest D is final at height h" under the protocol's own safety assumption. It is not a replacement for votes on a proposal, where a Byzantine leader can make honest validators sign different digests in one round. Both QUASI papers scope themselves this way ("external attestation"; "the protocol's safety and liveness arguments must establish which guarantees are required" [READ Det-QUASI §9]); the estimate above is mine.

---

## 8. What pqois should adopt, with the fact that justifies it

All recommendations are [INFERRED]; the right-hand column gives the facts they rest on.

| Decision | Recommendation | Facts |
|---|---|---|
| (a) Consensus votes / DAG blocks | One individual signature per validator per round over (round, digest or parent set, justification fields, H(release share)), under a key bound to (validator, round, type). Hash-based one-time keys in the Ax style if the validator set is fixed per epoch and keys can be pre-registered; otherwise ML-DSA. No aggregation inside consensus. | WOTS-TS: 592–952 B, verify 7.5–44 µs, 24 B registered key [v1.2 Table 13]. DQS shows certificates can be local events with constant-size messages and 2Δ strong-cert consistency [DQS Thm 1]. Equivocation = key reuse = self-incriminating [v1.2 §5.2; EIP-8530]. Per-validator payload rides for free in a hashed message (§5). ML-DSA-65 is 3.5–5.6× larger per vote and stateless. |
| (a′) What not to use for votes | Not QUASI, not a threshold signature, not 0-bit reveals for anything that names a digest. | QUASI's unforgeability assumes honest unanimity [QUASI §2 Remarks, Thm 2]; threshold signing is 3 rounds with a dealer or DKG and hides signers [TRaccoon]; 0-bit votes carry no message [v1.2 §5.2]. |
| (b) Finality certificates for light clients and bridges | Produce them off the critical path, per checkpoint, from the retained votes. Three candidates, in order of how little they assume: (1) at n ≈ 100, the plain list (40–64 KB of WOTS-TS, plus 480 B per signer of key and path for an outside verifier, or 222 KB of ML-DSA-65); (2) a leanVM-style hash-based SNARK over the hash-based votes: ~185–230 KiB, ~5 ms to verify, 0.4–3 s to prove; (3) if lattice assumptions are acceptable for this object, Aerie or Dovetail over lattice signatures: 62–109 KB, 5–37 ms, 0.13–0.25 s. A QUASI attestation on the finalized digest (2–32 KB in-protocol, 20–300 KB with key paths) is the smallest hash-only option and its restriction fits a finality statement, but it should be an addition, not the record, because of §4.3. | Table rows 3, 7, 8, 9, 13. EIP-8530 removes sync committees because 512 XMSS signatures per slot would add "about 1.2 MB to each block" and points light clients to proofs instead. Det-QUASI §7. Dovetail §4.6 on rank-1 Module-SIS instances and the November 2026 quantum-algorithm manuscript. |
| (c) Equivocation evidence | Two signatures by one validator under the same (round, type) key on different messages; a validator-local durable vote log written before sending; retention of individual votes for the unbonding window; a judge predicate that is proved never to fire on a rule-following validator. | Forensics Thm 4.1 (same-view case, k = 0) and App. D.1 (framing through a loose voting rule); Mallick–Chebolu (honest recovery lands in the overlap); Sei paper Q6 and Obs. 7.1 (evidence is either in the certificate or supplied by a retention policy). |
| Key lifecycle | Per-epoch key trees registered on chain before the epoch, leaf index a function of (round, type); a registry with a change delay; durable slashing-protection state as a hard requirement of the signer. | Ax Fig. 15; EIP-8450; EIP-8530 Leaf Reuse. |
| Release shares | If a share depends only on the round, pre-register its hash and let the reveal authenticate itself (24–32 B, no signature). If it depends on the digest, sign it inside the vote. | §5; L10 §2a. |
| Proof obligation before relying on DAG accountability | State and prove an (m, k, d) theorem for the chosen DAG commit rule, including indirect decisions. | No published result found (§4.2). |

---

## 9. Answer to the cold question

"What is the smallest and fastest known post-quantum quorum certificate for 100 to 1000 validators, does it keep per-signer accountability, and can a vote in that scheme also carry a per-validator release share bound to (round, digest)?"

There is no single winner; the three smallest objects each fail one of the other two tests.

1. **Smallest of all: a lattice threshold signature.** Threshold Raccoon: 12.7 KiB for any T ≤ 1,024, 0.23 ms to verify (Intel i7-12700), MLWE/MSIS in the ROM. Signing is a 3-round interactive protocol with ~41 KiB of traffic per signer and a dealer (Olingo adds a DKG at 11.3 KB signatures). It names no signers, so two conflicting certificates identify nobody, and it has no per-validator payload.
2. **Smallest hash-only: a Deterministic QUASI attestation.** About 2–3 KB at n = 100 and 21–32 KB at n = 1000 if the verifier already holds the one-time keys (my arithmetic: two hash values per signer); no aggregation step; about 255 hashes per signer to verify. No implementation or timing is published. Its unforgeability holds only when all honest signers sign the same statement. From two conflicting attestations a judge can prove as few as one culprit (up to 32 at n = 284 with balanced layouts). It cannot carry a per-validator payload.
3. **Smallest that keeps full accountability and payloads: a signer-identified SNARK aggregate, or below a few hundred validators simply the list.** Aerie over Falcon-512: 62–102 KiB for up to 1K signatures, 0.13 s to aggregate, 5.5 ms to verify (Apple M4 Max), Module-SIS in the classical ROM. Dovetail over ML-DSA: 106–109 KB, 0.17–0.25 s, 19–37 ms (M5 Max). Hash-only equivalent, leanVM over leanXMSS: 185–230 KiB, 0.4 s (M4 Max) to 2.6 s (16 cores), ~5 ms, at about 124-bit classical soundness. At n = 100 a plain list of Falcon or WOTS-TS signatures (40–64 KB) is smaller than all of these. In this family two conflicting certificates name their signers, so a third party can name the f+1 in the intersection (computationally, under the proof system's soundness, for same-round conflicts), and each validator's signed message can include a commitment to its release share, with 32 B per signer of payload commitment travelling alongside.

So: per-signer accountability and a share-carrying vote are available together only in family 3, at 40–230 KiB and 5–40 ms.

---

## 10. Points that contradict or constrain the pqois sketch

- "Hash-based votes and compact certificates": the literal Compact Certificates construction (Micali et al.) does not help at 100–1000 validators and discards most signer identities. The useful hash-based compression is a SNARK aggregate (leanVM), which today is 185–230 KiB.
- "Accountability with an external judge" conflicts with any certificate that hides or samples signers (threshold, compact certificate) and largely with QUASI. It is compatible with lists and signer-identified SNARK aggregates.
- "Shares carried on locked votes" rules out QUASI and threshold signatures for those votes; it fits individually signed votes.
- Hash-based one-time keys make crash-and-restart a slashable, key-compromising event for an honest validator. The sketch does not mention signer state.
- No published forensic-support theorem exists for DAG consensus; the sketch's accountability bullet is an open proof obligation, not something to cite.

---

## 11. What I did not read

- Dovetail §2–§3 (protocol construction) and appendices; Aerie §2–§5 proofs and Appendix C (I read the common-salt paragraph and §6 only).
- DKKW25 §3–§7 (framework, proofs, hash instantiations) and Tables 2–3 in full (the text extraction of the tables was scrambled; I took signature sizes from the LeanSig note and the leanXMSS spec instead). Hypercube paper beyond the abstract. LeanSig note §2–§5.
- leanVM specification (209 KB): only grepped for aggregation; no verification of the "124-bit" figure against its analysis.
- The current leanVM README: I have it only as a Kagi snippet (1,300 signatures, 204.4 KiB, 0.382 s, 5.163 ms); the copy in paperbin is from August 2026 and has older numbers (1,027–1,481 XMSS/s, 122–327 KiB).
- EIP-8292 and EIP-8450 beyond the parts quoted; EIP-8483, 8025, 8205 not at all.
- Compact Certificates §VIII (decentralized collection in Algorand) and Appendix B; whether Algorand state proofs use Falcon (memory only).
- Falcon+LaBRADOR beyond the abstract and Tables 1–2; LEASH (2026/2898) and Zhang–Zhang (2026/2936) not opened (both are in the mirror); Lemur known only through DQS Table 3; Squirrel only through Chipmunk's table.
- Threshold Raccoon security sections; Olingo beyond the abstract; Quorus and "Efficient Threshold ML-DSA" only as search snippets (6 parties for the latter; Quorus slides show timings up to 63 parties).
- PRAWNS and Fadavi–Jao–Jaques: relied on L10's reading.
- Forensics paper Appendix C proofs and the VABA algorithm listing. Polygraph and the lattice-agreement accountability paper in `~/dev/breadstuffs/pdfs/` were extracted but not read; `~/dev/breadstuffs/docs/reference/READING-ACCOUNTABILITY-2026-08-08.md` (agent-written) was skimmed by headings only and nothing from it is used here.
- ePrint 2022/1513 beyond its abstract; ABC++ beyond §1; the original ABC paper not at all; "Accountable Liveness", "Optimal Multilevel Slashing", "Accountable Safety Implies Finality": titles and snippets only.
- Alpenglow v1.2 §5.3 (Rotor, equivocation lemmas 56–58) only by grep.
- The Sei paper beyond the passages quoted; its candidate-by-candidate tables.
- Mallick–Chebolu §6–§9.
- Mysticeti and Cadence papers: not opened in this lane; the DAG argument in §4.2 is from general knowledge of their commit rules and is marked inferred.
- Kagi searches used: 10.

## 12. Files added

Added to `~/paperbin/` (each with a `pdftotext -layout` `.txt` beside it):

- `2026-ioffe-malkhi-marsh-ranchal-pedrosa-deterministic-quasi-aggregate-hash-based-signatures-2612.06526.pdf`
- `2026-centelles-dao-thaler-dovetail-aggregation-ml-dsa-signatures.pdf` (from the author's page, people.cs.georgetown.edu/jthaler/dovetail.pdf; PDF dated 20 Dec 2026; no arXiv or ePrint number found)
- `2026-mallick-chebolu-stateless-recovery-byzantine-quorum-safety-2610.07759.pdf`

Already present, not re-added: the Lie–Marsh paper (arXiv 2609.24689).

Appended to `WANTED.md`: `(L23) eprint 2026/2194` (Kondi, Kumar, black-box impossibility of threshold-signing standard hash-based signatures).

Not copied to paperbin: the three EIP markdown files and CFT-Forensics (arXiv 2305.09123, fetched by mistake while chasing a search hit; it is about crash-fault protocols and is not used). They remain in `F-work/dl/`.
