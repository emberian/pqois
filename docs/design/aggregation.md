# pqois: what aggregate signatures change

2026-12-21. Research lane. Nothing here is proved. One thing was run: Dovetail's released code, on a build box, on inputs shaped like our certificates (§1.3). Companion files in this directory: `limits.md`, `architectures.md` (A, B, C), `committees.md` (C-m), `thresholds-and-overlap.md`, `participant-trust.md` (PT). LS-02 is `../landscape/02-consensus-scalable.md`; F is `../prior-art/F-lit-pq-certificates-accountability.md`. Scripts and outputs are in `scripts/aggregation/`.

ember (2026-12-21), on learning that the 2026 lower bound leaves "a VRF, aggregation, or a static adversary" as the ways out:

> "WAIT! Dovetail is amazing, are we not exploiting it to its maximum beneficience?"

Standing context: classical standard (safety against f < n/3 Byzantine, crash faults added on top, nothing sampled); scale by many 1/3-safe instances; no $DREGG staking; an early negative tests a crude version.

**Tags.** `[READ src, lines a–b of N]`: I read those lines in this lane. `[READ via X]`: a lane file I read says so. `[RAN x]`: output of a script in `scripts/aggregation/`; `agg_costs` is a model with named constants, `demo` and `bench` are measurements on a cloud build host (16 shared vCPUs, EPYC-Genoa). `[WEB]`: a page fetched in this lane through a summarising fetch tool, so quotations are the tool's. `[SNIPPET]`: a search excerpt. `[G]`: a reading sub-lane's report, with its own line references, which I did not re-check. `[INFERRED]`: my reasoning, checked by nobody. `[GUESS]`: a constant with no source.

**Words.** A *certificate* is evidence that q registered keys of one instance signed a statement. A *list* is q signatures. An *aggregate* is one proof that q signatures exist. q = 2f+1 at n = 3f+1; with c crash faults on top, n = 3f+2c+1 and q = n−f−c. δ is the actual network delay, Δ its bound.

---

## 0. Answers in brief

1. **Yes, an aggregate that names its signers is the "succinct proofs over sets of signatures" row of LS-02's escape list, and with it a classical every-validator-counted BFT has O(n) messages per decision.** The bound (Ducros–Loss–Rambaud Thm 13) counts each signature in a bundle separately. An aggregate is one message that is evidence of q signers, and the proof's attack, which replays a simulated run to an isolated party by corrupting the signers whose signatures that party must see, would need all q of them (§2). No sampling, no VRF, no static adversary, no loss of resilience.
2. **It pays above a few hundred validators, and not at one hundred.** One Dovetail proof is 106–117 kB at any batch size from 3 signatures to 65,536. A quorum list of one-time hash signatures is that size at n ≈ 110–170; a list of ML-DSA-65 at n = 49 `[RAN agg_costs §1]`. Per-validator consensus traffic with a collector is about 110 kB per block at every n: the same as flat one-time-signature voting at n = 100, a tenth of it at 1,000, a hundredth at 10,000 `[RAN §2]`.
3. **The proof is fast enough to sit in the loop, on ordinary machines, for instances up to about a thousand.** Measured here: a quorum certificate for n = 1,000 in 0.61–0.82 s on 4 to 16 cloud vCPUs and 1.7–2.1 s on one; 0.21–0.25 s on the paper's laptop. Checking one costs 60–120 ms of one cloud core (25–37 ms on the laptop) `[RAN bench; READ Dovetail Table 6]`. Finality in the chained two-phase protocol is then about 0.7–0.8 s on the reference laptop and about 2 s on cloud hardware at δ = 50 ms (§3.3).
4. **For pqois's direction (many small instances) the gain is at the joints, not inside an instance.** A 31-validator quorum is 21 signatures: 51–69 kB as a list, 107 kB as a proof. One proof over the quorums of many instances is where it turns: 100 instances of 31 in one 111.6 kB proof against 6.95 MB of lists, proved in 0.96 s, measured; 1,000 instances in 198 kB against 50.9 MB by the model (§5).
5. **Aggregates keep forensic support, with two changes.** Two conflicting aggregates name their signers and convict the intersection: 34 validators from 215 kB at n = 100, 334 from 217 kB at n = 1,000, measured (§6). The conviction now rests on the proof system as well as on the signature scheme, so a break of the proof system frames honest validators; and one culprit cannot be extracted without both whole proofs or the raw signatures.
6. **Dovetail is not a general SNARK.** It proves one relation: N FIPS 204 signatures verify, pure mode, empty context. It cannot combine two aggregates, and its verifier needs every public key in the batch and time linear in the number of keys (§1). So it is a batch object made by whoever holds the raw signatures. It is not a light-client proof for someone who holds no registry, and not an incremental aggregate.
7. **Beyond votes, three things are worth having and three are not** (§7). Worth having: aggregating authorization signatures on items or transactions at a proposer (27,000 per second on the reference laptop); pqtr-mpc's per-round root signatures at n ≥ 100; and, for C1's dealing checks, plain batching under one shared challenge, which is no SNARK at all (52 CPU-seconds per validator per pool to an estimated 1–2). Not worth having: a proof over Route F fingerprints; an aggregate over release shares; a third-party proof of C1's share checks, which is impossible because each check is on a secret share.
8. **Risks** (§8): soundness is proved in the classical random-oracle model only; binding rests on Module-SIS instances of rank 1 to 4 over power-of-two cyclotomic rings, which the November 2026 quantum-algorithm manuscript's hypotheses cover (no running time follows from it); the code is an unaudited research release; a break forges certificates for everything at once. The reading sub-lane on this risk was stopped by the model's usage safeguards and I did not redo it; §8 reports only what Dovetail's own text and one sibling lane's summary say.

**The five places I would use it, with their costs.**

| | Use | What it buys | What it costs |
|---|---|---|---|
| W1 | Quorum and timeout certificates in a chained two-phase protocol with a collector (§3) | O(n) messages; about 110 kB per block per validator at any n; every validator counted at n = 10³–10⁴ | finality 0.7–2 s where flat voting has 3δ; ML-DSA votes (3.3 kB, stateless) in place of 952 B one-time votes; a prover at each leader or an untrusted helper; safety of the instance now rests on the proof system |
| W2 | A ratify step after a signature-free core decides (§4) | a transferable finality certificate and Casper-style accountability for Generic Simplex without touching its hot path; the proof system stays off the instance's own safety path | one signature per validator per ratified height, O(n) messages, one more hop for outside finality; no byte gain below n ≈ 110; the accountability statement is unproved |
| W3 | One proof over the quorums of many instances: an arbiter block, a cut (§5) | cross-instance atomic commit where the arbiter checks one proof per block; 62× to 260× fewer certificate bytes | the aggregator must hold every raw signature (51 MB per cut at 1,000 × 31); the verifier must hold every key (41 MB) and pay about 0.3–0.7 s per cut |
| W4 | Authorization signatures of items, transactions, admission spends, protocol posts (§7) | architecture B's item stream at 10⁴ items/s falls from 82 to 6 Mbit/s per base validator; archives lose 99.8% of signature bytes | a dedicated prover at the proposer (one reference laptop at 16,000–27,000 signatures per second, two 16-vCPU boxes); 1.3 kB registered keys in place of 24–32 B hash keys |
| W5 | C1 dealing checks, by a shared challenge and one batched check (§7.2) | 52 CPU-s per validator per pool to an estimated 1–2; grinding of the challenge removed | one more round in Prep; a beacon; not built |

What does not follow from Dovetail's existence: a subquadratic protocol for hash-only votes (that is leanVM's job, §8.4); a light client that holds nothing; a way to fold an epoch of certificates into one object.

---

## 1. Dovetail as an object a protocol can use

Source: Centelles, Dao, Thaler, PDF dated 2026-12-20 `[READ paperbin text, lines 1–935 and 1881–2712 of 4,638: abstract, §1–2.6, §3 opening, §3.8, §4, §5, §6; appendices A–E not read]`; the repository `github.com/a16z/dovetail` at `2beef369`, dated 2026-12-21 `[READ README.md 330 of 330 lines, specs/mldsa-cli.md lines 1–140 of 232, and the input generator]`.

### 1.1 Facts

| | |
|---|---|
| Relation | "for every ordered record (public_key, message) in the statement, a signature exists that passes FIPS 204 ML-DSA verification in pure mode with the empty context" `[READ README]`. A fixed relation; not a general-purpose argument |
| Parameter sets | ML-DSA-44, -65, -87; one set per proof |
| Batch sizes | powers of two from 256 to 65,536; "intermediate batch sizes can be padded up to the next power of two by repeating a valid record". Repeated keys, messages and records are allowed; each record has its own message `[READ §2.4, lines 860–863]` |
| Statement | the ordered public keys and messages. "The verifier receives only the ordered list of public keys and messages and the single proof." Messages at most 1 MiB each, 16 MiB in total |
| Proof | 106,269 B at 256 signatures to 117,021 B at 65,536, nearly independent of the parameter set `[READ Table 6]` |
| Proving | 0.165 s (256) to 2.7 s (65,536) for ML-DSA-44, 0.213 to 4.6 s for ML-DSA-65, on 18 threads of an Apple M5 Max; 0.31 to 10.5 GiB of memory. One thread: 11.3 s for 32,768, which is 22–33 times native verification `[READ Tables 6, 7, §5.2]` |
| Verification | 19–37 ms up to 1,024 signatures, 0.28–0.46 s at 32,768, one thread, distinct keys. Slower than checking the signatures natively below 8,192, faster above `[READ §5.1]`. Not succinct in the statement: "For every distinct public key, the verifier expands the matrix A and computes two dot products"; that pass is 67% of verification at 32,768 `[READ §5.3]` |
| Security | knowledge soundness "in the classical random-oracle model under Module-SIS"; application error below 2⁻¹¹⁸·⁹ plus Q·2⁻¹²⁸ for Q oracle queries. Chosen-key aggregate unforgeability, with no proof of possession, from strong unforgeability of ML-DSA `[READ Thm 4.7, 4.9, 4.10, Table 5]`. Not zero knowledge (Remark 4.1), which votes do not need |
| Setup | public: the commitment matrices are expanded from a hash (`H_setup`) `[READ Def. 4.3]` |
| Combining | "A Dovetail prover holds every signature of its batch, and combining two aggregates needs recursion", listed as future work `[READ §6]` |
| Code | Rust, MIT or Apache-2.0, "Unaudited research release", Akita pinned at one commit `[READ README]` |

Four details that a design has to respect:

1. **No context strings.** "Pre-hash mode (`HashML-DSA`) and non-empty contexts are unsupported" `[READ README]`. Our own wrapper signs with a FIPS 204 context per protocol (`pqtr_core::sig`, `try_sign_with_seed(&[0; 32], digest, ctx)` `[READ pqtr crates/pqtr-core/src/sig.rs, 66 of 66 lines]`; votes use `pqtr/mpc/v2/bft-vote` `[READ pqtr-mpc-improve §8]`). Those signatures cannot be aggregated as they are. Domain separation has to move into the signed bytes.
2. **A proof says nothing about how many distinct signers there are.** A statement may repeat one record 256 times. The verifier of a certificate must count distinct registered keys on the expected message itself (`demo/judge.py`; §1.3).
3. **The proof has a floor.** Three signatures cost the same 106 kB as 256.
4. **A key or a signature can fall outside the proved relation.** The relation caps matrix expansion and challenge sampling; a key over the cap "has no capped-relation witness for any message", with probability below 2⁻²⁰² per record `[READ §2.6]`. Registration should run the capped check once.

### 1.2 What "names its signers" means here

The statement is the list of (key, message) pairs, so an accepting proof says each named key signed its message, up to the knowledge error and the unforgeability of ML-DSA. A certificate on the wire is: a bitmap over the instance's registry (n/8 bytes), the message or the per-signer fields of the message, and the proof. With a canonical order (ascending index, padding by the first record) the statement is a function of those and is not sent `[INFERRED]`.

Each record has its own message. That is more than a BLS-style same-message aggregate gives, and three designs below use it: timeout certificates whose signers report different views (§3.4), votes on different tips (§3.3), and one proof over many instances' heads (§5).

### 1.3 What was run

Dovetail built at `2beef369` with Rust 1.99.1 on a cloud build host (AMD EPYC-Genoa, 16 shared vCPUs, 32 GB), in `<remote scratch>`, under a 12 GB memory cap at nice 15. Proof sizes for distinct-key batches are byte-identical to the paper's Table 6 (106,269; 108,085; 110,402; 112,763 for ML-DSA-44; 107,461; 109,261; 111,580; 113,552 for ML-DSA-65).

Timing, median of 3 fresh processes, the CLI's own timers, verification on one thread `[RAN demo/bench.py → demo/measured.json]`; the paper's column is Table 6 (M5 Max, 18 threads):

| Set | N | prove, paper | prove, 16 vCPU | 4 vCPU | 1 vCPU | verify, paper | verify, 1 vCPU |
|---|---|---|---|---|---|---|---|
| 44 | 256 | 0.165 s | 0.54 | 0.52 | 1.11 | 23.6 ms | 58–85 ms |
| 44 | 1,024 | 0.214 | 0.69 | 0.61 | 1.71 | 24.7 | 63–96 |
| 44 | 4,096 | 0.358 | 0.83 | 1.46 | 4.40 | 61.6 | 194–198 |
| 44 | 16,384 | 0.778 | 1.37 | 3.50 | 12.1 | 152 | 347–359 |
| 65 | 256 | 0.213 | 0.64 | 0.66 | 1.42 | 35.6 | 87–102 |
| 65 | 1,024 | 0.252 | 0.76 | 0.82 | 2.11 | 36.7 | 102–116 |
| 65 | 4,096 | 0.437 | 0.89 | 1.68 | 5.55 | 99.2 | 229–250 |
| 65 | 16,384 | 1.032 | 1.68 | 4.60 | 16.0 | 253 | 545–554 |

The box had load 0.6–2.5 from other tenants, so these are upper bounds. Reading: a cloud machine is 1.6–3.3 times slower than the laptop at proving and 2.2–3.9 times at verifying. Below about 2,000 signatures proving is a fixed cost that 4 cores handle as well as 16.

Certificates `[RAN demo/bft_scenarios.rs, demo/judge.py; outputs in demo/out/]`. A generator signs BFT-shaped messages with test keys; the stock `dovetail prove` and `verify` do the rest; `judge.py` does what a certificate verifier does with the statement. Two runs: n = 100 with ML-DSA-65 and a cut of 100 instances of 31; n = 1,000 with ML-DSA-44 and a cut of 1,000 instances of 4.

| Object | n = 100, ML-DSA-65 | n = 1,000, ML-DSA-44 |
|---|---|---|
| Quorum certificate (q signers, one message) | 107,468 B; proved in 0.70 s | 108,115 B; 0.74 s |
| Timeout certificate (q signers, each its own message) | 107,402 B + 8 B per signer; 0.65 s | 108,119 B + 8 B per signer; 0.62 s |
| Two conflicting certificates, same view | intersection 34 = f+1, equal to the planted equivocators; evidence 215,099 B | intersection 334 = f+1; 216,643 B |
| One valid vote repeated 256 times | proof verifies; 1 distinct signer; certificate rejected | same |
| Cut: every instance's quorum on its own head, one proof | 100 × 31: 2,100 signatures, 111,601 B against 6,948,900 B of lists (62×); 0.96 s | 1,000 × 4: 3,000 signatures, 110,347 B against 7,260,000 B (66×); 0.85 s |

Controls `[RAN demo/out/tamper.txt]`: the n = 100 certificate is rejected with one signer's message changed by a bit, with one signer's key swapped for a registered key that did not sign, with the other certificate's statement, and with one proof byte flipped; the untouched pair is accepted.

Not run: batches above 16,384; ML-DSA-87; a long-lived verifier that reuses its setup (the CLI builds it per call; the README says it "depends only on the parameter set and record count; build once and reuse"); anything over a network.

---

## 2. The bound, and which way out this is

Ducros, Loss, Rambaud, eprint 2026/479 `[READ mirror text, lines 1–131, 262–300, 385–416, 987–1180 of 1,799; the proof of Thm 13 past its statement not read]`.

Thm 13: Byzantine agreement among n parties, plain CRS, partial synchrony, "a standard adaptive adversary corrupting at most t < n parties", pairwise authenticated channels, "we distinguish between signature transmissions and plain-message transmissions". If, in the run where the network is synchronous from the start, nobody is corrupted and all inputs agree, the total of plain-message plus signature transmissions is at most εnt/3, then the success probability is at most (2+ε)/3 + ν/3.

The model is what matters. Signatures are "abstract and incompressible tokens": parties "can only create/copy/verify the signatures one-by-one via their local buffer", and "we count each σ_α separately, even if multiple appear in the same buffered message" (§5.1). The proof idea (§2.2): isolate one party P_V before GST and feed it a simulated run in which the others have the other input; "to deliver to P_V a simulated message that contains idealized signatures, the adversary ensures these signature tokens exist in the real execution by corrupting, on demand, the parties whose signatures appear in the simulated bundle". If few signatures travel, the expected number of distinct signers that reach P_V is small and the adversary stays within t.

An aggregate breaks the counting and the attack together `[INFERRED]`:
- It is one message, and a party that accepts it has evidence of q = 2f+1 signers. In the buffer model there is no such object.
- To feed P_V a simulated aggregate, the adversary needs an accepting proof for a statement naming q keys. By knowledge soundness and unforgeability it needs q signatures on the simulated statement, so q corruptions, which is more than t.

Accounting for one fault-free view `[RAN agg_costs §3]`:

| n | bound's scale n·t/3 | flat votes, signature transmissions per step | collector relaying the list | collector relaying one aggregate |
|---|---|---|---|---|
| 100 | 1,100 | 9,900 | 6,800 | 100 signatures in, 100 aggregates out |
| 1,000 | 111,000 | 999,000 | 668,000 | 1,000 in, 1,000 out |
| 10,000 | 11,110,000 | 99,990,000 | 66,680,000 | 10,000 in, 10,000 out |

LS-02 §2's table of escapes has this row already: "Succinct proofs over sets of signatures | recursive SNARKs or batch arguments; PKI + CRS | Boyle–Cohen–Goel (second construction), Fernando–Gelles–Komargodski; in practice Ethereum's EIP-8530" `[READ LS-02, lines 49–82]`. Three things are different in December 2026 `[INFERRED]`:
- It needs no recursion. The tree protocols need a proof that merges up a tree; a collector protocol needs one flat batch.
- It runs in a fifth of a second for a thousand signers, where the hash-based aggregate the earlier lanes priced takes 0.4–2.6 s and is twice the size (limits.md §10).
- It keeps the classical setting whole. The other rows give up adaptivity, or a slice of resilience, or agreement for a fraction of honest parties. This row gives up nothing in the model; what it adds is a cryptographic assumption (§8).

What the bound still says, and aggregation does not change: linear is the good case. Each faulty leader costs a view, and f of them cost O(n·f) `[READ HotStuff-2, lines 1–60 of 400: "O(n²) worst-case communication, optimistically linear communication"]`. Messages are not bytes: the aggregate is the size of 33 ML-DSA-65 signatures, which is why the byte crossover against flat voting sits near n = 100.

---

## 3. W1: a linear-communication post-quantum BFT at the classical standard

### 3.1 The protocol, design L

Chained, two-phase, leader collects: the shape of Jolteon, with HotStuff-2's or Jolteon's view change `[READ Jolteon arXiv 2106.10362, pp. 3–6 of the PDF: Figures 1–2, Table 2; READ HotStuff-2 eprint 2023/397, lines 1–60 and 200–300 of 400]`. Both papers assume threshold signatures; Jolteon's footnote 2 notes that the deployed DiemBFT did not use them. The changes for aggregates are mine `[INFERRED]`.

- **Vote.** An ML-DSA signature, empty context, over a digest of (domain tag, instance, epoch, view, block id). Sent to the next leader and to r − 1 backup collectors (r = 2 or 3).
- **Quorum certificate.** Bitmap and one proof. The collector proves over every vote it holds when it starts, not only q of them: padding makes the extra records free, and a vote inside a proof needs no separate retention (§6).
- **Proposal.** The block carries the certificate of its parent. 110 kB rides with the block through whatever disseminates blocks, so no node sends n copies of a certificate by itself.
- **Commit.** Two adjacent certified blocks in consecutive views (Jolteon's 2-chain rule).
- **Timeout.** A signature over (domain tag, instance, epoch, view, the view of my highest certificate). A timeout certificate is a bitmap, one small integer per signer, and one proof with a different message per record. The proposal after a bad view carries it together with the one quorum certificate whose view is the maximum. Voters apply Jolteon's rule: the block extends a certificate at least as high as every view reported in the timeout certificate.
- **Thresholds.** The verifier counts named signers, so one proof format serves q = 2f+1, q = n−f−c with crash faults on top, weighted counts, or the quorum dial of C-m §2.1. A threshold signature fixes its threshold at key generation; this does not.
- **Keys.** Plain registration of ML-DSA keys. No distributed key generation, no proof of possession (unforgeability is in the chosen-key model), no per-epoch key trees, no signing state.

### 3.2 Costs at n = 100, 1,000, 10,000

`[RAN agg_costs §1, §2, §4]`. Bytes per decided block, payload excluded. "Flat one-time" is Quantumglow's shape (a 1,036 B vote and a 76 B reveal to every peer, F §1.3). "Signature-free" is Generic Simplex with 1/3-VA as `scripts/costs.py` models it (13 unsigned messages of a guessed 64 B per peer per view, plus one signed COMMIT). "Collector" columns are design L. Latencies for design L use the paper's laptop figures; cloud figures follow in §3.3.

| | n = 100 | n = 1,000 | n = 10,000 |
|---|---|---|---|
| **Messages per view** | | | |
| flat one-time | 19,800 | 2.0·10⁶ | 2.0·10⁸ |
| signature-free | 128,700 | 1.3·10⁷ | 1.3·10⁹ |
| collector | 200 | 2,000 | 20,000 |
| **Per validator, inbound** | | | |
| flat one-time | 110 kB | 1.11 MB | 11.1 MB |
| flat ML-DSA-65 | 675 kB | 6.81 MB | 68.2 MB |
| signature-free | 180 kB | 1.81 MB | 18.2 MB |
| collector, list of ML-DSA-65 | 222 kB | 2.21 MB | 22.1 MB |
| collector, Dovetail ML-DSA-65 | 107 kB | 109 kB | 114 kB |
| collector, leanXMSS + leanVM | 189 kB | 233 kB | 259 kB or more (a single aggregate above 1,000 signers is not priced by any source I have) |
| **Collector, inbound votes** | 341 kB | 3.4 MB | 34 MB |
| **Total, all validators** | | | |
| flat one-time | 11 MB | 1.11 GB | 111 GB |
| collector, Dovetail | 11 MB | 113 MB | 1.17 GB |
| **Certificate an outsider can check** | | | |
| list of one-time signatures with keys and paths | 96 kB | 955 kB | 9.55 MB |
| list of ML-DSA-65 | 222 kB | 2.21 MB | 22.1 MB |
| Dovetail ML-DSA-65 | 107 kB | 109 kB | 114 kB |
| signature-free | none | none | none |
| **Time** (δ = 50 ms) | | | |
| flat, three steps | 0.15 s | 0.15 s | 0.15 s, if 89 Mbit/s of votes per validator at one block a second were acceptable |
| collector: one view, then commit, reference laptop | 0.31 s, 0.72 s | 0.37 s, 0.83 s | 0.94 s, 2.06 s |
| **CPU to check one certificate** | 36 ms laptop, 87–102 ms cloud core | 37 ms, 102–116 ms | 140 ms; cloud between 229 and 554 ms |

Readings `[INFERRED]`:
- At n = 100 design L saves nothing in bytes over flat one-time voting and costs four times the latency. It is the wrong tool inside a hundred-validator instance.
- At n = 1,000 it is a tenth of the bytes and about 0.8–2 s to finality. This is the regime LS-02 §0 described as having nothing better than all-to-all.
- At n = 10,000 it is the difference between possible and not. Every validator is counted, the fault bound is f < n/3 with no sampling error, and each validator's consensus traffic is about 1 Mbit/s at one block a second. Committee designs get to this size by counting a sample.
- With a list in place of the aggregate the collector shape is worse than flat voting. The escape is the proof and nothing else about the topology.

### 3.3 Where the proving time goes, and how to hide it

One view is δ (proposal out), δ (votes in), a native check of the votes (17–19 µs each on the laptop, `[READ Table 6, native column]`), and one proof. Commit needs two certificates: about 5δ + 2·(check + prove) + one verification `[INFERRED; RAN agg_costs §4]`.

| | n = 100 | n = 1,000 | n = 10,000 |
|---|---|---|---|
| reference laptop, δ = 50 ms: view / commit | 0.31 / 0.72 s | 0.37 / 0.83 s | 0.94 / 2.06 s |
| reference laptop, δ = 150 ms | 0.51 / 1.22 s | 0.57 / 1.33 s | 1.14 / 2.56 s |
| 4–16 cloud vCPUs, δ = 50 ms, from measured proving (0.64, 0.76, about 1.3 s) and a guessed 2.5× on native checks | about 0.75 / 1.65 s | about 0.95 / 2.0 s | about 1.9 / 4 s |

Ways to keep the prover from setting the pace:

1. **Separate ordering from payload.** Blocks carry references to data that is disseminated on its own schedule, so throughput does not depend on the view time. Standard `[RECALLED: Narwhal-style separation; not read here]`. This is the first thing to do and it needs no new argument.
2. **Votes on different tips in one certificate.** A stable leader streams blocks at network speed; each validator signs the latest block it has validated; when the prover is free it proves over whatever votes arrived, and the certificate counts, for block B, every signer whose signed tip extends B. Per-record messages make this one proof. Certificates then come at prover cadence and blocks at network cadence. The lock and commit rules for such certificates are not written down and not proved `[INFERRED]`.
3. **Not: propose on an unproved quorum.** The tempting shortcut is to propose the next block with the bitmap alone and send the proof later. I worked it through and it fails one of two ways. If voters treat the unproved claim as a lock, a leader that claims a quorum that does not exist leaves them locked on a block no honest leader can justify. If they do not, the two-chain commit loses its premise (f+1 honest voters locked on the committed block) and a later conflicting block can gather a quorum while the first chain's proofs are produced afterwards from real votes. So the certificate, proved, travels with the proposal `[INFERRED]`.
4. **Anyone may prove.** The prover adds no trust: a proof either verifies or does not. A leader on a small machine hands its votes to any helper. A helper can stall and cannot forge. This makes proving a job where one honest capable participant suffices, the kind C-m §6.3 opens to anyone. Ethereum's draft makes the same choice: "A node MAY opt in as an aggregator", with no stake threshold `[WEB EIP-8292]`.
5. **Split by key range above about 16,000.** Without recursion k collectors give k proofs side by side. 65,536 signatures take 2.7 s in one proof and 0.78 s as four of 16,384 on four machines. Below 4,096 splitting gains nothing because the cost is fixed.
6. **Hardware.** Dovetail lists GPU proving as future work. I would not plan on it.

**Responsiveness.** The protocol still moves at δ and not at Δ when leaders are honest, but a view cannot be shorter than the proof. The timeout must cover the slowest honest leader's proving time, so prover speed becomes part of the timing assumption: a correct leader with a slow prover looks faulty. Item 4 is the mitigation.

### 3.4 View change and collector failure

- **A faulty or slow collector** is a faulty leader. It can withhold the certificate (a timeout), choose which q votes to include (which matters for rewards and service records, not for safety), or produce two certificates for one block with different signer sets (harmless). It cannot make a certificate for a block that lacks q votes.
- **Cost of a bad view** `[RAN agg_costs §5]`. Timeout certificate plus the highest quorum certificate, ML-DSA-65: 215 kB at n = 100, 224 kB at 1,000, 281 kB at 10,000. As lists: 444 kB, 4.4 MB, 44 MB. Jolteon's own table has "view-change communication: quadratic" because its timeout certificate contains "2f+1 signed (round, highest QC) messages" `[READ p. 3, Table 2]`; with a different message per record that object is one proof and eight bytes a signer, measured at 107–108 kB (§1.3). Timeout messages themselves still go all-to-all in Jolteon's pacemaker (3.4 MB per validator in that view at n = 1,000), or to the next t+1 leaders once per epoch of t+1 views in HotStuff-2's `[READ Fig. 2]`.
- **Never send a certificate where a number will do.** HotStuff-2 has each party send "its locked certificate to the leader" after a timeout. With 96-byte certificates that is nothing; with 110 kB ones it is 110 MB into the leader at n = 1,000. Parties send the view and hash of their highest certificate, and the leader fetches the one it lacks `[INFERRED]`.
- **Redundant collectors.** Votes to r collectors cost r·n messages. With r = f+1 it is quadratic again; r = 2 or 3 covers one or two slow machines.

### 3.5 What it gives up against flat voting

Latency (two proofs to finality). CPU at every validator (one 60–120 ms check per certificate on a cloud core, against microseconds per vote). The hash-only property: votes are lattice signatures and safety also rests on a lattice argument (§8). The many-witnesses property: in flat voting every honest node sees every vote; here only collectors do (§6.3).

---

## 4. W2: decide without signatures, then ratify with one signature each

For an instance small enough that flat messages are cheap (pqois's instances), keep the core as it is and add one step `[INFERRED throughout]`:

1. The instance decides with Generic Simplex, MAC-authenticated, as architecture A describes. No proof system is involved.
2. A validator that has decided height h signs **ratify(instance, epoch, h, chain digest at h)**. Rule: sign only a digest that extends every digest it ratified before. The record is written to durable storage before the signature leaves (Mallick–Chebolu, via F §4.1; pqtr-mpc-improve §8 names the same gap).
3. Signatures go to a collector. The certificate is q of them: a list below about n = 50, one aggregate above.
4. A height is final for anyone outside, and for any step that crosses an instance boundary, when a certificate for it or for a descendant exists.

What it buys:
- **A transferable certificate for a signature-free core.** limits.md §10: "Signature-free consensus produces nothing a third party can check." Here the core stays signature-free and the certificate costs n messages.
- **Accountability with no witness.** Two certificates for conflicting chains share at least 2q − n ≥ f+1 signers, and each of them signed two ratifications of which neither extends the other. The evidence is the two certificates and the block headers between the two heights. No lock, no view, no third object: a ratification is never legitimately followed by a conflicting one, so there is no honest pattern for a judge to mistake. This is the shape F §4.4 asks for ("disagreement requires same-round double-signing at one well-defined step") and C-m §4 calls Casper's statement restated. It holds for any number of faults, since it counts signers, not honest parties. limits.md §9 has "No published forensic theorem covers Simplex"; this would be one, for the ratify step, and it is not proved.
- **The proof system is off the instance's own safety path.** If it breaks, forged certificates fool outsiders and frame validators; the members' own decisions still rest on MACs and quorum intersection.
- **Deployed relative.** Solana's draft SIMD-0772 "adds an opt-in post-quantum finality signal": validators "broadcast signed finalization votes after replaying blocks that Alpenglow has directly finalized", ML-DSA-44, beside the fast votes `[SNIPPET, the draft's summary as returned by search]`.

What it does not buy:
- Bytes at n = 100: a ratify certificate is 107.5 kB as a proof, 96 kB as a one-time-signature list for an outsider, 222 kB as an ML-DSA-65 list `[RAN §1]`. The aggregate wins against one-time lists only above n ≈ 110–170. Its advantages at 100 are stateless keys and W3.
- Protection of members from each other. Above f faults, honest members can decide differently on the MAC path with no certificate on either side. The rule "final means certified" makes every *certified* disagreement accountable; it does not make the uncertified one impossible.
- Fewer messages in the core: still 13·n² small ones.

---

## 5. W3: many classical instances, composed

### 5.1 Three objects

`[INFERRED; sizes RAN agg_costs §6, §7, §14]`

- **Receipt.** A leaf (an event in instance I), its path to a head, and I's certificate for that head: about 0.8 kB of leaf and path plus the certificate, which every receipt at that head shares.
- **Cut.** For a set of instances, each one's certified head. As one aggregate it is a single proof over every (key of I_j, head message of I_j) record.
- **Resolution.** An arbiter instance R's certified statement that a lane resolved to commit or to fail (PT §4.5; architectures.md §2.1).

A certificate of instance I is checkable by anyone who holds I's *descriptor* (PT §1.1): the registry of ML-DSA keys, the threshold, the succession rule.

### 5.2 Where one instance's certificate should be a list

| n | q | list, ML-DSA-44 | list, ML-DSA-65 | proof |
|---|---|---|---|---|
| 4 | 3 | 7.3 kB | 9.9 kB | 106–107 kB |
| 31 | 21 | 51 kB | 69 kB | 106–107 kB |
| 64 | 43 | 104 kB | 142 kB | 106–107 kB |
| 100 | 67 | 162 kB | 222 kB | 106–107 kB |
| 1,000 | 667 | 1.61 MB | 2.21 MB | 108–109 kB |

A group of four or thirty-one should publish its signatures. A list also verifies in a fraction of a millisecond with no proof system. The aggregate is for what happens to those signatures next.

### 5.3 One proof over many quorums

`[RAN agg_costs §6; the 100 × 31 and 1,000 × 4 rows are also measured, §1.3]`. ML-DSA-44; "cut" is the proof plus 80 B per head plus bitmaps; times are the paper's laptop.

| instances × size | signatures | lists | cut | ratio | prove | verify, one thread | keys the verifier holds |
|---|---|---|---|---|---|---|---|
| 100 × 4 | 300 | 734 kB | 116 kB | 6× | 0.20 s | 19 ms | 525 kB |
| 1,000 × 4 | 3,000 | 7.3 MB | 191 kB | 38× | 0.36 s | 62 ms | 5.2 MB |
| 100 × 31 | 2,100 | 5.1 MB | 119 kB | 43× | 0.36 s | 62 ms | 4.1 MB |
| 1,000 × 31 | 21,000 | 50.9 MB | 198 kB | 258× | 1.35 s | 0.28 s | 40.7 MB |
| 100 × 100 | 6,700 | 16.2 MB | 121 kB | 134× | 0.51 s | 85 ms | 13.1 MB |
| 900 × 100 | 60,300 | 146 MB | 199 kB | 732× | 2.7 s | 0.54 s | 118 MB |
| 3,000 × 100 | 201,000 | 487 MB | 742 kB | 656× | 4 proofs, 2.7 s each | 2.1 s | 394 MB |

Who makes it: anyone who collects the lists. It is the any-trust job again; a cut aggregator can omit an instance and cannot invent a head.

Limits, all from §1.1:
- **The aggregator's bandwidth is the lists.** 51 MB per cut at 1,000 × 31.
- **The verifier pays for the whole cut.** It needs all 31,000 keys and about a third of a second, even if it cares about one instance. So a cut proof is for full participants: an arbiter's validators, another instance's validators, an archive. A party interested in one small instance asks for that instance's list.
- **Cuts do not merge.** Two cut proofs cannot be combined without the raw signatures. A hash-based aggregate can (§8.4).

**A cut without an arbiter is still worth something** `[INFERRED]`. Each coordinate is a certified head of a chain. If every instance is safe, any two valid cuts have a join (the later head per instance), so valid cuts form a lattice without anyone agreeing on them. That gives readers consistent snapshots (limits.md §2: "a sequence of comparable cuts") in the architecture with no privileged base. It does not give simultaneity or freshness, and it decides nothing.

### 5.4 Cross-instance atomic commit at the classical standard

The protocol is PT §4.5's, with groups in place of individuals `[INFERRED]`:

1. **Found.** The parties fix an arbiter instance R, a lane id, the outcomes {commit, fail}, a deadline in R's time, and the descriptors of the k participant instances. R certifies the founding record.
2. **Lock.** Each participant instance I_j orders a lock on its object: the successor state on commit and on fail are both fixed now. The lock receipt is a leaf, a path, and I_j's certificate.
3. **Resolve.** Anyone relays the k lock receipts to R. R's validators check each certificate against the descriptor in the founding record, and R orders commit; at the deadline with receipts missing, R orders fail. R certifies the outcome.
4. **Apply.** Each I_j orders the outcome on presentation of R's receipt, which its validators check against R's descriptor. For commit they also check the lock receipts of the other participants. (Corrected 2026-12-22, `atomic-commit.md` §3.2. The participant column of the table below counts R's receipt only; commit adds k − 1 lock receipts, which cost what they cost R.)

- **Safety.** Safe participants agree if R is safe, and commit implies that every participant certified its lock whatever R does (`atomic-commit.md` §3). No instance is sampled and no probability enters beyond the cryptography. An unsafe I_j can double-spend its own object, harming whoever accepted that object (PT §5.2) and leaving two conflicting certificates. An unsafe R can tell different participants different outcomes. In both cases two receipts of one roster convict f + 1 of its members. A double sale on successive versions need not leave such a pair.
- **Liveness.** R live; each I_j live for its own apply. Failure at the deadline is an absence decision, which needs a standing body (C-m §2.5): R is one.
- **Messages.** Each instance's own agreement, plus 2k+1 relayed receipts. Nothing is sent between the validators of different instances.

What aggregation changes, per transaction, with ML-DSA-65 and depth-20 paths `[RAN agg_costs §7]`:

| participants | arbiter | k | receipts sharing a head | R checks, lists | R checks, best of list or proof | participant checks, lists / best |
|---|---|---|---|---|---|---|
| 31 | 31 | 2 | 1 | 141 kB | 141 kB (lists win) | 70 / 70 kB |
| 31 | 31 | 2 | 100 | 3.1 kB | 3.1 kB | 1.5 / 1.5 kB |
| 100 | 100 | 2 | 1 | 445 kB | 217 kB | 223 / 108 kB |
| 100 | 100 | 5 | 1,000 | 5.3 kB | 4.7 kB | 1.1 / 0.9 kB |
| 1,000 | 1,000 | 3 | 1,000 | 9.1 kB | 2.9 kB | 3.1 / 0.9 kB |

Three readings:
- **Sharing a head matters more than the certificate format.** One certificate per participant block covers every lock in that block.
- **The arbiter's proposer should prove one aggregate over all the participant heads its block cites.** R's validators then check one proof per block. For a block citing 100 heads of 31-validator instances that is 119 kB and 62 ms in place of 5.1 MB of lists. This is what makes an arbiter serving thousands of small instances cheap to validate, and it is architecture B's base with the admission check set to "the instance's own certificate" (architectures.md §2.1, third setting), at a cost near the first.
- **R's own certificate should be an aggregate once R has more than about 50 validators**, since every participant in every lane checks it.

With no third party: one participant instance can serve as R (two-phase commit with a participant as coordinator), at the price that it holds the timeout and so moves last; minidregg's rule that "the last required domain keeps its abort until the others are ready" is the form `[READ via architectures.md §2.1]`. A union of the participants as one body has a composite quorum (q_j from each I_j), which a single aggregate certifies in one proof; agreement inside such a body is not worked out here.

### 5.5 Hand-offs and light clients

- **Hand-off.** The old roster certifies the new descriptor. To check a certificate at epoch e a verifier needs every hand-off from a descriptor it trusts. Without recursion that is one certificate per hand-off, and the keys dominate `[RAN agg_costs §14]`: at n = 1,000 with a tenth of the keys replaced each time, 100 hand-offs are 240 MB as lists and 30 MB as aggregates, of which 19.5 MB is new keys. Several hand-offs can be proved in one batch after the fact, by an archive that kept the signatures.
- **Old keys.** An aggregate does nothing about a past roster signing a second history. ML-DSA is not forward secure; the remedies are the ones limits.md §3 lists (erase old keys, which nobody can audit; anchor in other authorities). A hash-based one-time tree with erased leaves is forward secure by construction, which is a point for hash-based votes at this one joint.
- **Light clients.** A client of a small instance wants the list (51 kB and 21 hashes of work at n = 31). A client of a large one wants the aggregate and must hold the registry: 1.3–2 kB per ML-DSA key, 131–195 kB at n = 100, 1.3–2 MB at 1,000. The key registry, not the certificate, is the light client's cost. Hash-based keys are 24–52 B.

---

## 6. Accountability

### 6.1 What the forensics paper needs, and whether an aggregate supplies it

Sheng, Wang, Nayak, Kannan, Viswanath, arXiv 2010.06785 `[READ breadstuffs' PDF as text, lines 360–420, 690–730, 1155–1200, 1400–1500 of 2,606: §3 definitions, Thm 4.1, Thm 5.1, §7; the rest via F §4.1]`.

Their assumption: "Some protocols … use threshold signatures. For forensic purposes, we assume multi-signatures instead … the resulting aggregate signature is denoted by a pair σ = (σ_agg, ε), where ε is a bitmap indicating whose signatures are included … We define the intersection of two aggregated messages to be the set of replicas who sign both." A Dovetail certificate is that pair. So `[INFERRED]`:

| Result | Evidence the paper uses | With aggregate certificates |
|---|---|---|
| Same view (Thm 4.1, 5.1, case e = e′): "The quorums commitQC for v and commitQC for v′ intersect in t+1 replicas … No additional communication is needed (k = 0)" | two certificates | unchanged; measured in §1.3 |
| Different views, HotStuff-view (Thm 5.1): a prepareQC "formed between e and e′, whose value is different from v and whose e_qc ≤ e", held by one honest witness | two certificates and one more | unchanged, if votes carry the field. The message is arbitrary bytes, so they can |
| LibraBFT (Thm 7.1), (n−2, 1, t+1): the vote covers Hash(block including highQC), so "any replica has access to the full blockchain" | the chain | unchanged; in design L the certificate is in the block |
| Jolteon-style timeout certificates | not treated in the paper | the timeout certificate is one proof naming every signer and its reported view; it is in the proposal, so every voter holds it |
| PBFT with MACs (Thm 4.2), no support | — | no change: an aggregate over nothing is nothing. This is the signature-free core, and why §4 adds a signed step |
| Above 2t faults, none | — | no change for lock-based protocols. The ratify step of §4 is not lock-based and is not covered by that impossibility; its statement is unproved |

### 6.2 What changes

1. **The standard of proof.** With a list, a culprit's guilt rests on unforgeability of the signature. With an aggregate it rests also on knowledge soundness of the argument. F §4.3 records Ethereum's draft doing exactly this ("attester slashings carry a proof for each of their attestations in place of a signature") and the Sei profile's rule that aggregate evidence stands "under the soundness theorem".
2. **Framing.** A break of the proof system lets an adversary produce an accepting aggregate that names honest validators as signers of anything. With lists, framing one validator means forging its signature; here one break frames everyone. Two defences `[INFERRED]`:
   - *Self-audit.* Every validator checks every certificate that names it. A forged quorum certificate with at most f real signers names at least f+1 honest validators who did not sign. Each knows at once. f+1 signed denials of one certificate contain an honest denial, so they are a proof that the proof system or a key has failed: a breaker that moves the instance to lists.
   - *Penalties need raw signatures or an undenied aggregate.* Whoever proved an aggregate held the signatures. A named validator who denies is shown its two signatures (7 kB) or is not penalised. This requires retention of the signatures behind ratify or checkpoint certificates for the evidence window, not of every vote.
   Self-audit detects; it does not prevent. A network adversary with a forged certificate can show it to the at most f honest validators it does not name and withhold it from the rest, and those validators commit on it. Preventing that needs an echo round, which is quadratic (the Distributed Quorum Signature approach of F §1.3).
3. **No single-culprit extract.** One signature cannot be opened out of an aggregate. The two proofs convict all f+1 at once at 215 kB, which is 6.3 kB per culprit at n = 100 and 0.65 kB at 1,000, so this is rarely a loss.

### 6.3 What is lost with the collector topology, apart from aggregation

In flat voting every honest node sees every vote, so an equivocation is seen by everyone whether or not a certificate forms. With a collector `[INFERRED]`:
- A double vote is evidence only if both votes surface. A vote appears in a certificate or stays at a collector. Hence the rule of §3.1: prove over every vote held, and keep unproved conflicting votes as raw evidence.
- A validator that sends vote A to the designated collector and vote B to an accomplice is caught only if B is ever used, at which point B is in a public certificate and A is in a certificate or in an honest collector's store.
- Nobody but the collectors can say who was silent. Service records (C-m §6.2) then depend on collectors' bitmaps. Proving over all votes received helps; a collector can still omit.

### 6.4 Summary

Forensic support that needs only the signer sets of certificates survives aggregation unchanged, with the standard of proof moved onto the argument. Support that needs every vote to be public survives only for votes that reach a proof. Support for the ratify step is stronger than for a lock-based protocol and unproved. An honest validator can now be named by a forged proof, so penalties should rest on an aggregate the accused does not deny, or on raw signatures.

---

## 7. Beyond votes

### 7.1 What can be proved with what

Dovetail proves ML-DSA verification and nothing else. Its authors "expect Dovetail's pattern to apply wherever standardized hashing and prime-field or modular arithmetic must be proved together", naming "Merkle-authenticated state transitions paired with arithmetic constraints" and "recursive proof composition for lattice-based SNARKs … (such as Jolt compiled with Akita)" `[READ §6, lines 2699–2706]`. That is a pattern, not code. For general statements the options and their measured rates, from the reading sub-lane `[G]`:

| System | Relation | Rate | Proof | Combining |
|---|---|---|---|---|
| Dovetail | ML-DSA batches only | 27,000 ML-DSA-44 signatures/s; its Keccak stage about 860,000 permutations/s (18 threads, M5 Max) | 106–117 kB | none |
| Jolt with Akita | any RISC-V program | 1.79 million cycles/s (M4 Max); about 3,300 cycles per Keccak permutation, so about 540 permutations/s | 82–94 kB | a 2→1 verifier is 2.6·10⁸ to 1.0·10⁹ guest cycles; no wall-clock figure exists; the sub-lane's estimate is 150 s or more per merge |
| leanVM | guest programs on a small instruction set | 1,300 leanXMSS signatures in 0.746 s (M4 Max); about 230,000–700,000 Keccak permutations/s | 204–265 KiB | measured: 2→1 in 0.16–0.22 s, 321 KiB |
| Flock (hash-based, batches of one circuit) | includes Merkle paths | 30,000 Keccak permutations/s per core | 351–490 KiB | not given |

So anything that is not an ML-DSA signature is provable today only by the hash-based or the general-VM route, at 2 to 4 times Dovetail's proof size or at a thousandth of its speed.

### 7.2 The candidates

| Candidate | Statement | Verdict | Numbers |
|---|---|---|---|
| **Authorization signatures on items or transactions** | N ML-DSA signatures, distinct keys and messages | **Yes.** Dovetail's own use case | architecture B's base at 10⁴ items/s: 82 Mbit/s per validator with a 952 B one-time signature per item, 6.3 Mbit/s with 72 B items and one aggregate a second; the proposer proves 16,384 records in 0.78 s per second on the reference laptop and 1.37 s on 16 cloud vCPUs, so one laptop or two boxes `[RAN agg_costs §13; bench]`. Archives keep 3.5 B per signature in place of 2,420 |
| **Admission keys** (L24: one-time hash keys, 0.3–2.1 kB per spend, via limits.md §6) | spends | **A trade.** Dovetail cannot aggregate hash signatures. ML-DSA-44 admission keys would be aggregatable: nothing per spend on the wire but an index, and 1.3 kB per minted key in every validator's registry against 24–32 B. leanVM aggregates the hash keys as they are, at about a fifteenth of the signatures per second `[INFERRED from the rates above]` | unlinkability comes from the shuffle either way |
| **pqtr-mpc round roots** (each party signs one Merkle root per round; "ML-DSA-65 … 2 signatures per party per session", posted on chain, pqtr-mpc-improve §9) | n signatures on n different roots | **Yes at n ≥ 100, with no new code** once the context string is moved | root posts downloaded per validator per session: 669 kB → 222 kB at n = 100 (3×), 6.7 MB → 291 kB at 1,000 (23×), 13.4 MB → 365 kB at 2,000 (37×); at n = 16 the lists are smaller `[RAN §9]`. The 167 Merkle paths per party (38 kB) are untouched |
| **The epoch union** (C-m §2.4 item 3, D2) | every pool member's vote once per epoch | **Yes, as a separate signature on the epoch's checkpoint.** The slot votes themselves carry a 608 B lottery ticket each, which Dovetail cannot absorb | n = 10⁵: 2 proofs, 244 kB, against 161 MB; n = 10⁶: 11 proofs, 1.4 MB, against 1.6 GB, 30 s of laptop proving per epoch, 5.9 s to verify on one thread, and a 1.3 GB key registry `[RAN §10]`. D2's "hard object", the outsider's checkpoint proof, becomes megabyte-sized for full nodes. For a client without the registry it stays hard |
| **Release shares** | q signed shares | **No.** The share (1,152 B of a 4,593 B release vote, pqtr-mpc-improve §8) is payload and is not compressed; F §5 says the same. Once the key is rebuilt it checks itself and nobody needs the shares or their signatures | an aggregate over the signatures alone saves about 37% of a release's bytes at n = 100 (308 kB → 194 kB) for the validators who needed the shares anyway |
| **Route F fingerprints** (L12 §3.2: each validator hash-commits its shares for an epoch and posts one 6–16.5 B fingerprint per key) | "my committed leaves have these fingerprints" | **No.** Route F costs 58–116 B per key at generation and 0–64 B at release, hash-only `[READ L12 report, the Route F lines]`. A proof per validator per epoch would be 100 kB or more in the Dovetail pattern (no code) or 250 KiB with leanVM, to replace 0.4–0.8 MB of fingerprints per validator per epoch, and would add a lattice assumption to a hash-only mechanism | L12 already lists the succinct variant as unnecessary |
| **C1 dealing checks** (pqtr-c1-v2 §4.2: 667 Prep dealings × 77.6 ms = 52 CPU-s per validator per pool at n = 2,000) | below | **Not by a third-party proof. Yes by batching.** | below |

**C1 in detail.** The check is `verify_share`: hash the recipient's own (x_share, y_share) to a leaf, open it under the dealer's root, derive a 384 × 8192 challenge matrix R from (session, block, dealer, root), and test R·x_share + y_share = v(α_party) against the dealer's posted polynomial v `[READ pqtr crates/pqtr-c1/src/v3s.rs, lines 395–540]`. Of the 77.6 ms, 48.2 ms is "once per dealing to expand the challenge" and 29.4 ms the rest `[READ pqtr-c1-v2 §4.2]`.

- **A third party cannot prove it for you.** The witness is your secret share. Only the dealer could prove that all n shares are consistent, which is a different statement and a different protocol.
- **Batching, no SNARK** `[INFERRED; not built]`. Let all dealers of a pool post their roots first; derive one R for the pool from a beacon value that did not exist when the roots were posted; dealers then post v. A recipient expands R once and checks one random linear combination over the dealers: R·(Σ ρ_d x_d) + Σ ρ_d y_d = Σ ρ_d v_d(α). What remains per dealing is a leaf hash of 69 kB and one polynomial evaluation. Estimate from operation counts: 1–2 CPU-s per pool in place of 52, a factor of 25 to 50. The split of the 29.4 ms is not measured, so the estimate could be off by a factor of two either way. A failed batch is bisected to the bad dealer, and the per-dealer norm check stays. Two further effects: the dealer can no longer grind its root for a favourable challenge, so the proven slack moves from the 2⁻¹⁹² figure (20.4) toward the single-challenge one (15.6), which pqtr-c1-v2 §0 prices at 0.1 bit of decryption margin for the current profile (1.44 against 1.33) and 0.3 bit for the specification's (0.41 against 0.08); and Prep gains a round and a dependence on the beacon. Pools are dealt ahead of use, so the round is affordable.
- **A dealer-side proof in the Dovetail pattern** `[HYPOTHESIS]`. The dealer would commit the bits of its shares, prove the leaf hashes with the Keccak argument (about 10⁶ permutations per dealing at n = 2,000: a second or two at Dovetail's rate), prove low degree as congruences modulo q, and prove the norm exactly from the bits. If it existed it would replace 4.1 MB of projection polynomials per dealing with about 110 kB (2.7 GB → 73 MB per validator per pool, 37× `[RAN §11]`), remove complaints about bad envelopes, and replace the 15.6–20.4× slack of the projection test with an exact bound. That shrinks the dealt-mask term by about four bits. The margin it returns is smaller, because the notes name other terms (the rounding of v, the c1 term) as already the larger ones at the current profile; its main effect would be on the release budget, which was cut from 2⁴⁰ to 2³⁶ to make room for the slack `[READ pqtr docs/c1/v2/IMPLEMENTATION_NOTES.md, the A2 row and §2.2 lines only]`. It would not cut CPU: by ratio transfer the dealers' proving is 3 to 12 times all the checking it replaces `[RAN §11]`, and 667 proofs per pool still cannot be merged. No code and no costed design exists; the exact ℓ₂ norm needs a sum of squares that overflows the 64-bit field as it stands. I list it because margin and release budget, not bytes, are what C1 is short of.

---

## 8. Risks

### 8.1 What the security statement is

- **Classical random-oracle model.** Fiat–Shamir over a many-round sum-check argument, with a rewinding extractor ("executes the prover at most 4(Q+2)·Tree runs in expectation") `[READ Thm 4.7, 4.10]`. No quantum random-oracle proof is claimed. The sub-lane reports the same for Akita ("no QROM proof, no zero knowledge") and for leanVM's formal statement ("quantum security not proved") `[G]`. So the lattice and the hash-based aggregates are alike here: each is a post-quantum assumption with a classical proof.
- **Module-SIS of low rank over power-of-two cyclotomic rings.** `[READ §4.6]`. The first commitment has outer rank 2 modulo p = 2⁶⁴ − 59; its inner matrix has rank 2 or 4 modulo p or a 23-bit prime, over rings of degree 512 or 1,024. The second commitment has inner rank 1 at batch sizes 256, 1,024 and 4,096. The opening's root has rank 1 at 4,096 and 32,768, and "Akita fixes compression maps at rank 1". The estimator figures are "169 bits or more" for the instances modulo p, "matching its estimate for forging ML-DSA-65", and 238 or more for the small-modulus ones; "These estimates exclude the extraction factor" and "do not account for attacks using ring structure".
- **The November 2026 manuscript.** Dovetail's words: it "gives quasi-polynomial-time quantum algorithms for module lattices of polylogarithmic rank over power-of-two cyclotomic rings. Its worst-case Module-SIS theorem has no lower limit on ring degree … Dovetail's commitment matrices lie over power-of-two cyclotomic rings with more columns than rows, satisfying these hypotheses … few columns suffice for the inner matrices." And: "Because the manuscript leaves running-time constants unspecified, no concrete running time follows. The manuscript also calls its algorithms galactic." The authors list raising every instance to rank at least 2 as future work, with the compression maps needing "a change to Akita's protocol". The qsag literature watch adds from the manuscript's own limits section: "Not practical for the parameter sets of ML-KEM and ML-DSA", "The Module-SIS parameters of ML-DSA are not treated" `[READ via qsag-lit report §2, which read the abstract and limits section]`.
- **What I did not establish.** Whether the theorem's norm bound reaches what a binding break needs at these parameters; what its running time evaluates to at rank 1 or 2; what the audit (eprint 2026/3153), the thermodynamic argument (arXiv 2612.02416), the Split-Sieve paper (eprint 2026/3399) and the LaBRADOR error report (eprint 2026/2898) add. I gave these to a reading sub-lane; it was stopped by the model's usage safeguards and returned nothing, and I did not do that reading myself. This is the largest gap in this file.
- **Code.** "Unaudited research release … Proof interchange requires the same pinned revision and profile." One day old when this was written.

### 8.2 What a break costs, by where the aggregate sits

`[INFERRED]`

| Use | If the argument's soundness fails |
|---|---|
| W1, certificates inside the protocol | forged quorum certificates: safety of the instance is gone for whoever sees them |
| W2, ratify after a signature-free decision | members' own decisions are unaffected; outsiders and other instances can be shown a forged finality; validators can be framed |
| W3, cuts and arbiter blocks | an arbiter can be shown forged lock receipts and resolve a lane on locks that do not exist; the participants' own state is intact, so the loss is the atomicity of those lanes |
| W4, authorization | forged authorization of items: theft from whoever's key is named |
| Evidence | false convictions |

A break is silent and total for every consumer at once. That is unlike a validator fault, which is bounded by f and leaves evidence.

### 8.3 Mitigations

`[INFERRED]`

1. **Keep it off the path where members protect themselves** (W2 before W1), and let small instances publish lists.
2. **Make the proof system a choice in the acceptance policy.** A certificate is (statement, system tag, proof). A relying party's policy (PT §1.3) says which systems it credits: a list, Dovetail, a hash-based aggregate, or two of them together. Nothing in the formats then depends on one argument, and a party that distrusts lattices pays for lists or for the hash-based proof.
3. **Two independent aggregates where it matters.** ML-DSA votes under Dovetail and hash-based votes under leanVM, both required: 3.3 kB + 2.4 kB per vote, 107 kB + about 250 KiB per certificate, two provers. Forgery then needs both arguments to fail. Affordable for a ratify or checkpoint step, not per block.
4. **Self-audit and the denial breaker** (§6.2).
5. **ML-DSA-65 or -87 votes.** Proof size and time barely change with the parameter set. This does nothing for the commitment's own instances, which are the lower-rank ones.
6. **Raw signatures retained** for ratify and checkpoint certificates, so that a suspected forgery can be settled and penalties do not rest on the argument alone.

### 8.4 The hash-based alternative, role by role

leanXMSS signatures aggregated by leanVM, as Ethereum's drafts use them. Figures: 2,404 B per signature in the Keccak instance (F §2 row 6); 1,300 signatures → 252 KiB in 0.746 s on an M4 Max, 7.8 ms to verify, "128-bit ROM (64-bit QROM) soundness, no proximity gap conjecture" by its README `[READ via qsag-lit §3]`; a 2→1 merge in 0.158 s, 321 KiB `[G, from the README]`; 1,500 signatures in 2.24 s on a fanless 8 GB laptop as five leaves and a merge `[WEB ethresear.ch post of 2026-11-08]`; EIP-8292's own figures, an earlier setting, are 185–227 KiB and 2.6–11 s for 1,000 signatures on 16 to 2 cores, "roughly 124-bit classical and 62-bit quantum", and "there are currently no explicit protocol rewards or penalties for aggregators" `[WEB EIP-8292]`.

| | ML-DSA + Dovetail | leanXMSS + leanVM |
|---|---|---|
| Assumption | Module-SIS and Module-LWE, classical ROM | hash functions, classical ROM (recursion across levels is heuristic: its formal statement says so `[G]`) |
| Vote | 2,420–3,309 B, stateless | 2,404 B, one leaf per (slot, type): a restart that re-signs breaks the key (F §1.5); pqtr-mpc deleted its one-time signer for this reason |
| Public key | 1,312–1,952 B | tens of bytes |
| Certificate, 1,000 signers | 108–109 kB | 227–252 KiB |
| Proving, about 1,000 signers | 0.21–0.25 s laptop; 0.6–0.8 s on 4–16 cloud vCPUs (measured here) | 0.75 s laptop; 2.6–11 s in the EIP's setting |
| Throughput | 27,000 signatures/s | about 1,700 signatures/s |
| Different message per signer | native | supported, with the unfavourable case unmeasured (F §5) |
| Merging aggregates | no | yes, measured |
| Fits | W1, W4, and W3 where one party can hold the lists | cuts assembled from instances' own aggregates without moving signatures; folding hand-off chains; clients with no registry; anyone who wants hash-only assumptions |

The two are complements more than rivals. The format in §8.3 item 2 lets an instance choose, and lets a cut aggregator re-prove what it was given in whichever system its readers credit.

### 8.5 The prover, and the small participant

- **Proving is not a privilege.** Up to n ≈ 1,000 a 4-vCPU machine proves a certificate in under a second and one core in about two; memory is under 0.4 GiB `[RAN bench; READ Table 6]`. At n = 10,000 the same machines need about 2.5–3 s (4 vCPUs) and 8–11 s (one), interpolated between the measured sizes, so a small validator cannot lead at a one-second cadence without a helper, and the helper is untrusted.
- **Verifying is what everyone pays.** 60–120 ms of a cloud core per certificate up to n ≈ 1,000 and 0.35–0.55 s at 16,000 signers `[RAN bench]`. At one certificate a second and n = 10,000 a one-core validator spends about a third of its CPU on certificates. A verifier that caches key expansions would shrink the per-key pass; the cache is 21.9 kB per ML-DSA-44 key and 38.9 kB per ML-DSA-65 key `[READ specs/mldsa-cli.md]`, and the released verifier does not use one.
- **Aggregators at scale.** At n = 10⁵–10⁶ each aggregator takes in 165 MB of votes per decision `[RAN §10]`. That is a datacentre role. It can omit and delay; it cannot forge. Whether anyone is paid for it is as open here as in EIP-8292.
- **Fairness.** No stake, no weight, no special hardware is needed to vote. A participant with a phone-class device can vote and can check lists of small instances. It cannot cheaply check a 30,000-key cut.

---

## 9. For the sibling files

- **limits.md §1, Ducros–Loss–Rambaud row, and LS-02 §11.2 observation 1** ("a cleverer message pattern on the current primitives cannot do it"): still true for hashes, MACs and one-time signatures. Add: a collector with a signer-naming aggregate is the cheapest of the listed escapes for an instance above a few hundred, costs no resilience, and is measured (§3).
- **limits.md §10** ("No constant-size post-quantum quorum signature is known"): Dovetail is not constant either (the verifier needs the keys and linear time), but 106–117 kB up to 65,536 signers at 0.2–2.7 s changes "produce certificates per checkpoint, off the vote path" from a necessity to a choice for n ≤ 10⁴.
- **limits.md §9 and F §4.2** ("No published forensic theorem covers Simplex"): §4's ratify step gives a statement to prove that does not depend on the core's lock rules.
- **architectures.md §1.1** (A's "Outsiders" bullet) and **§1.5**: at n = 1,000 the checkpoint certificate is 109 kB, not "635 kB (or a ~227 kB aggregate)"; A's "post-quantum wall near 10³" moves to about 10⁴ if votes may be ML-DSA.
- **architectures.md §2.1 and §2.6**: the base's admission check can be the strongest setting (the instance's certificate) at about the cost of the weakest, by one aggregate per base block (§5.4); the "about 80 Mbit/s if each item carries a 952 B signature" row becomes 6.3 Mbit/s (§7.2).
- **committees.md D2**: the epoch union's checkpoint proof (§7.2). **C-m §4**, "an assembly's output must be individual and attributable": an aggregate that names signers keeps both, so union counts across assemblies still work on aggregates, provided the raw votes met in one prover.
- **participant-trust.md §1.3**: the proof system belongs in the acceptance policy (§8.3 item 2). **PT §1.2**: the "Large quorum" row's 96 kB per cut becomes about 107 kB as an aggregate, and stays there at n = 1,000.
- **pqtr**: move domain separation out of the FIPS 204 context if any signature is ever to be aggregated (§1.1 item 1); pqtr-mpc's root posts are the first place it pays (§7.2); the shared-challenge batch check for C1 Prep (§7.2) is independent of everything else here.

---

## 10. How each claim could be wrong, and a first test

| Claim | How it could be wrong | First test |
|---|---|---|
| An aggregate escapes Thm 13 | the proof may adapt to a model with compressible evidence by counting attested signers instead of tokens; I did not read the proof | read §5.2 of eprint 2026/479 and try to restate the simulation with an oracle that issues aggregates; control: the linear threshold-signature protocols must not be ruled out |
| Design L is Jolteon with different certificate bytes | proving over all votes held, timeout messages that sign a number, and fetching certificates by hash each touch a proof obligation | write the message formats and re-check Jolteon's appendix A lemma by lemma; then the Lean model beside Generic Simplex |
| Tip votes in one certificate are safe (§3.3 item 2) | ancestor credit changes what a lock means | state lock and commit for it and search small cases, before anything is built on it |
| Two conflicting ratify certificates convict f+1 at any fault count (§4) | "extends everything I ratified" may be unprovable from two signatures when the chains fork below both heights; a restart may make an honest validator break it | prove it in Lean for the engine's chain type, with the durable-record assumption explicit; control: the judge never fires on a rule-following trace |
| Latency figures | δ and the native-check times on cloud hardware are guesses; nothing ran over a network | a four-host run of collect, prove, disseminate, with the real verifier in the vote path |
| Cut proofs verify in 0.06–0.3 s | measured only to 4,096 records here, with process start included; the paper's figures are for a laptop | run 32,768 distinct keys on forge with a long-lived verifier |
| The shared-challenge batch check for C1 (§7.2) | soundness of one R for many dealers under the projection lemma with a union bound; the beacon's bias; the split of the 29.4 ms | implement `verify_share_batch` in pqtr-c1 and time it at n = 2,000; re-derive the slack with one challenge and 667 dealers; I read neither ENP24 nor eprint 2026/1920 |
| The dealer-side proof would restore C1's release budget | exact ℓ₂ norms in this stack may cost more than the hashing; the envelope encryption must be inside the statement to remove complaints; the mask term may not be what limits the budget | redo pqtr-c1-v2's noise table at slack 1; then cost one dealing on paper against Dovetail's stage table (its Table 8), before any code |
| Self-audit gives a breaker | f+1 denials can come from f Byzantine and one honest validator whose key leaked | decide whether a leaked key and a broken argument need to be told apart; both justify falling back to lists |
| Proving is within reach of small machines | forge's vCPUs are shared; a home machine may throttle | repeat `bench.py` on a quiet box and on a 4-core consumer machine |
| Every risk statement in §8.1 | I read one paper's own account of its exposure | have someone read the five texts named there |

---

## 11. What I read and what I did not

**Read in this lane.**
- Dovetail: lines 1–935 and 1881–2712 of 4,638 (through §3 opening; §3.8; all of §4–§6). Not the protocol's eight stages in detail (§3.1–3.7), nor appendices A–E (the proofs).
- The Dovetail repository at `2beef369`: README, `specs/mldsa-cli.md` lines 1–140 of 232, the input generator and the files it calls (`figures.rs`, parts of `input.rs`, `scheme.rs`, `statement.rs`). Not the prover or verifier sources.
- eprint 2026/479: lines 1–131, 262–300, 385–416, 987–1180 of 1,799.
- LS-02: lines 1–142, 174–204, 269–284, 295–407 of 476. `limits.md` 243 of 243; `architectures.md` 329 of 329; `committees.md` 530 of 531; `thresholds-and-overlap.md` 530 of 530; `participant-trust.md` lines 1–116, 204–262, 291–330 of 563.
- F: lines 1–230 of 327. The qsag literature watch: lines 1–21, 39–70, 87–97 of 193.
- BFT Protocol Forensics: the passages listed in §6.1. HotStuff-2: lines 1–60, 200–300 of 400. Jolteon: pp. 3–6 of the arXiv PDF.
- pqtr: `pqtr-mpc-improve.md` lines 1–25 and 254–327 of 340; `pqtr-c1-v2.md` lines 1–47 and 154–250 of 283; `v3s.rs` lines 395–540; `pqtr-core/src/sig.rs` in full; `docs/c1/v2/IMPLEMENTATION_NOTES.md`, the grep hits for the challenge and slack (about 30 lines); the L12 report's Route F lines only.
- Web, through a summarising fetch: EIP-8292; the ethresear.ch post "Folding vs full-verifier recursion for PQ signature aggregation in leanVM" (2026-11-08). Six Kagi queries, saved in scratch.

**Through the sub-lane `[G]`, unchecked by me:** Akita, its setup-deferral paper, Aerie, Zhang–Zhang, Alloul, the leanVM specification and formal statement, Hotwire, LaBinius, Flock, BitZ, Magnetar, and two search extractions (the leanVM README, a Jolt pull request).

**Not read.** The proof of Thm 13. Jolteon's proofs. HotStuff, Kauri, Handel, Narwhal (memory only). ENP24 and eprint 2026/1920 behind C1's dealing proof. SIMD-0772 beyond a search excerpt. The Sei profile beyond F's quotations. ABC++ and Casper FFG (the statements I lean on in §4 are from F and from memory). Everything named in §8.1's fourth bullet.

**Not done.** No proof. No protocol written to the level of message formats. No network run. No measurement above 16,384 signatures or of ML-DSA-87. `agg_costs.py` is a model: its inputs are Dovetail's Table 6, sizes from F, and three guesses that are marked in the file (64 B unsigned messages, 100 B vote framing, 80 B per head).

## Files

- This file: `~/dev/pqois/docs/design/aggregation.md`
- `scripts/aggregation/agg_costs.py`, `agg_costs.out`: the model, §1–§14. Run with `python3 -I`.
- `scripts/aggregation/demo/`: `bft_scenarios.rs` (a Dovetail example that writes BFT-shaped signed inputs; copy into `crates/dovetail-cli/examples/` and add an `[[example]]` entry), `judge.py` (certificate verifier and judge), `run_demo.sh`, `bench.py`, `summarize.py`, `measured.json`, and `out/` (judge transcripts, prover receipts, `summary.txt`, `tamper.txt`).
- Build tree used for the runs: `a cloud build host:<remote scratch>` (3.1 GB: toolchain, Dovetail at `2beef369`, inputs and bundles). Nothing of this lane is running there.
- Added to `~/paperbin/` with a `.txt`: Jolteon and Ditto, arXiv 2106.10362.
- `WANTED.md`: nothing added; every ePrint paper I opened was in the mirror.
