# pqois core v3: a signature-free instance with one signed message per height

2026-12-21. Design lane. This file replaces the instance core of `architecture-v2.md` §2.1–2.2 (v2 below) with one stack: a MAC-authenticated agreement protocol inside each instance, and one ML-DSA-signed *ratify* message per validator per height. That one message is the finality receipt, the accountability evidence, the carrier of the validator's release share, and the input to a Dovetail aggregate. It also makes the finality rule for a release something the sender chooses. The rest of v2 (composition, construction A, tickets, venues, cells) is unchanged. §2 states the one protocol this design needs and that nobody has written down: signature-free agreement with crash faults on top. `open-problems.md` now carries it as problem (d).

**Tags** as in v2. `[READ x]`: I read it in this lane, at the place named. `[READ via X]`: a sibling file says so with its own tag, and I did not reopen the source. `[RAN x]`: output of `scripts/v3/core_v3_costs.py`, which is arithmetic on stated inputs and measures nothing. `[WEB]`: a page fetched in this lane. `[MEMORY]`: recall, unchecked. `[INFERRED]`: my reasoning, checked by nobody.

**Sources by short name.** v2 = `architecture-v2.md`; OP = `open-problems.md`; AG = `aggregation.md`; CS = `../landscape/consensus-2026.md`; E = `../prior-art/E-lit-mcp-simplex-sigfree.md`; PAPER = the consensus-release paper and its Isabelle development (`isabelle/coupling/Consensus_Coupling.thy` for the release locales); PK = the packed-pool report. Papers are cited by IACR ePrint or arXiv number. All of them except UpRight were read from local copies.

---

## 0. The stack in ten lines

`[INFERRED; each line is argued below]`

1. **Roster.** n ≥ 3f + 2c + 1, quorum q = n − f − c. Today, because of the gap in §2, run with c = 0 in the descriptor (n ≥ 3f + 1, every silent member counted against f).
2. **Agreement.** Signature-free, all messages MAC-authenticated: Generic Simplex with 1/3-VA (the SMR engine already built, with Lean safety proofs) or Forget-IT at 3f + 1, both 3δ in the good case with a 7Δ view; Floor-IT at 5f − 1 for 2δ.
3. **Ratify.** After deciding height h, each validator writes one record to durable storage and then signs one ML-DSA-65 message ⟨RATIFY, instance, epoch, h, closing digest of the epoch before, chain digest, its release shares⟩. It may sign only a digest that extends the last digest it ratified and adds at least one block to the closing digest, under one closing digest per epoch (`atomic-commit.md` §4.3). This is the unsampled ABC ratifier and Orcaella's post-vote: the same object.
4. **Finality** for anyone outside the instance is k RATIFY messages on one chain, with k ≥ q. The relying party picks k.
5. **Certificates.** A list of signatures below about 50 members; above that, one Dovetail aggregate made by the next leader or by any helper. A collector can delay a certificate but cannot forge one.
6. **Accountability.** Two certificates on conflicting chains convict at least k + k′ − n ≥ f + 1 signers, for any number of faults, and never an honest member whose ratify record is durable. A fork of the MAC'd agreement that yields no conflicting certificates convicts nobody.
7. **Release.** The sender names a release rule ρ = (threshold k, timing). R1 sends the share in RATIFY (4δ). R2 sends it once the member holds a k-certificate (5δ; it can also ride in the next height's RATIFY). R3 sends it after the certificate has stood for 2Δ\* with no fork alarm.
8. **What the rule buys.** At most one chain can ever open while b ≤ 2k − n − 1, whatever the agreement protocol did. R2 survives fork recovery up to the same bound. R3 survives up to b ≤ k − 1, provided delays stay under Δ\*. R1 survives recovery only up to f.
9. **Recovery and handover.** A fork is recovered from the instance's own signed RATIFY messages and stored certificates (Orcaella §3.3). A handover must keep every latent-final block, because a latent-final block is a latent release (RAI, ePrint 2026/3288).
10. **Participant-chosen quorums.** Any Friend of Yours (ePrint 2026/2937) is the agreement for parties who share no instance. A quorum declaration is already a construction A policy. The released-key beacon can serve as its coin only by putting one beacon instance on everyone's safety path; a post-quantum VSS inside the protocol is the real fix.

---

## 1. One height, concretely

### 1.1 The roster and the identities the proofs use

`[RAN scripts/v3/core_v3_costs.out, last block]`. At the minimal roster n = 3f + 2c + 1:

| Quantity | Value | Role |
|---|---|---|
| q = n − f − c | 2f + c + 1 | what a member can always wait for |
| ⌈(n + f + 1)/2⌉ | = q | Hydrangea's block-certificate threshold: at the minimal roster all three of its slow-path thresholds coincide at q |
| 2q − n | f + 1 | two quorums share a correct member |
| q − f − c | f + 1 | the members of a quorum that are correct *and stay up*: whatever one correct member saw from a quorum, every correct member eventually sees at least this much of |
| q − f | f + c + 1 | correct members of a quorum, crashed ones included |
| q > 2n/3 | only if c = 0 | needed by single-process exclusion rules such as UAC's Lemma 1 (§2.3) |

So the numbers that IT protocols use at 3f + 1 (2f + 1 for "collect", f + 1 for "one correct member") have exact analogues at 3f + 2c + 1, *except* where a rule needs a quorum larger than 2n/3.

### 1.2 Message flow

The chain advances one height per decided block. Block payloads travel by separate data dissemination; the agreement messages carry digests.

| t (good case) | Who → whom | Message | Authentication | Content |
|---|---|---|---|---|
| 0 | leader → all | PREPARE(h, view, digest) | MAC | proposal; Forget-IT checks it against the member's guard |
| δ | all → all | VOTE-1 | MAC | the digest |
| 2δ | all → all | VOTE-2 | MAC | lock and guard, after q VOTE-1 |
| 3δ | (local) | decide | — | q VOTE-2 for one digest |
| 3δ | all → all, or → 2 collectors | **RATIFY** | **ML-DSA-65** | (domain tag, instance, epoch, h, closing digest of epoch − 1, chain digest, R1 shares); the closing digest is signed and not sent, since every member holds it; sent only after the durable write |
| 4δ | (anyone) | k-certificate | list or Dovetail | final under rule k; R1 items open |
| 4δ | all → all, or posted | R2 shares | none needed: each share is checked against its member's committed calendar | or carried in RATIFY(h + 1) |
| 5δ | (anyone) | — | — | R2 items open |
| bad view | all → all | echo-1/2/3 (Forget-IT) or candidate/ready (1/3-VA) | MAC | at most 9 broadcasts per member per view in Forget-IT (Thm 3); 7Δ view |

The agreement phase, its view change and every timeout are MAC'd `[READ 2026/355 §3 (model), §4.1, Thms 2–3]`. RATIFY is the only signature on the instance's own path. Transactions are signed by their senders, or carry per-validator MAC tags (O'Grady–Policharla, CS §1.2); either way that is outside the core.

**Why ratify after deciding, not sign the votes.** ABC's ratifier composes after *any* closed-box agreement: each process signs its pre-decision, and two conflicting quorum certificates convict their intersection (ePrint 2025/1277, Alg. 2, Thm 2) `[READ §4]`. Orcaella's post-vote gadget is the same object, seen as a finality rule. It "treats the base protocol as a black box", and each replica "post-votes only for certified extensions of its previously post-voted log" (arXiv 2607.04789v3 §2–3) `[READ]`. The extension rule is AG §4's "sign only a digest that extends every digest it ratified before". It turns the ratify into a chain-wide forensic object: a validator's last RATIFY summarizes all its earlier ones, so it keeps one record.

**What not to take from ABC++.** ABC++'s subquadratic cost and its 1-delayed adaptive model come from VRF-sampled SUBMIT committees and Erdős–Rényi flooding (Alg. 2 lines 11–14, Alg. 4) `[READ 2025/1277 §4–5]`. pqois uses the unsampled form, which the paper describes as "a single round of all-to-all communication where parties sign and broadcast their value". That is ABC (JPDC 2023): quadratic when flat, linear with a collector, and secure against a strongly adaptive adversary because the evidence is signatures.

### 1.3 Aggregation: what, by whom

- **Flat (n up to about 50).** Every member broadcasts RATIFY, and every member holds the list. A list of ML-DSA-65 signatures beats one Dovetail proof below n ≈ 49 `[READ via AG §0 item 2]`.
- **Collector (n above about 50).** RATIFY goes to the next leader and one backup. The collector proves over every RATIFY it holds, not only q of them, and the next PREPARE carries the certificate: a bitmap, the per-signer fields (8 B plus the R1 shares), and the 107–109 kB proof `[READ via AG §3.1, §1.3]`. Any party holding the raw messages may prove; a helper can stall a certificate and cannot forge one (AG §3.3 item 4).
- **Not aggregated: the shares.** They ride as per-signer fields of the statement, because Dovetail's verifier receives each record's message anyway. AG §0 item 7 rules out a proof over shares, and nothing here needs one.
- **Domain separation goes into the signed bytes**, since Dovetail supports no FIPS 204 context string `[READ via AG §1.1]`.
- **Cuts and arbiter blocks** over many instances' ratify certificates are AG §5, unchanged.

### 1.4 Latency

`[RAN core_v3_costs.out, "Latency"; δ = 50 ms, proving times from AG §1.3]`

| | message delays | n = 100 | n = 1,000 |
|---|---|---|---|
| decision inside the instance (good case) | 3δ | 0.15 s | 0.15 s |
| R1 release, outside finality, flat | 4δ | 0.20 s | 0.20 s |
| same, collector with a Dovetail proof | 5δ + prove | 0.89 s | 1.01 s |
| R2 release, flat | 5δ | 0.25 s | 0.25 s |
| R2 release, collector | 6δ + prove | 0.94 s | 1.06 s |
| Floor-IT core (5f − 1) + ratify, flat | 3δ | 0.15 s | 0.15 s |
| a bad view | + up to 7Δ | | |

Compared with v2: signed-vote Tendermint with the release share on the precommit was 3δ plus the round-key pads (v2 §2.2). Here the share is never sent before the member decides, so the round-key layer and its pads (3.3 MB per 1,024 rounds at n = 100) are not needed in the core. The price is one δ.

### 1.5 Bytes per validator per height

`[RAN core_v3_costs.out]`. Payload excluded. Inputs: RATIFY = 3,309 B signature + 64 B header + one 32 B share = 3,405 B; MAC'd messages are 64 B each (AG's guess; Vantage reports 16 B tags).

| | n = 100, (f, c) = (20, 19), q = 61 | n = 1,000, (200, 199), q = 601 |
|---|---|---|
| MAC'd agreement, good case, inbound | 12.7 kB | 128 kB |
| MAC'd agreement, one bad view | 57 kB | 575 kB |
| **Flat ratify: total inbound** (and about as much outbound) | **350 kB** | **3.53 MB** |
| **Collector: total inbound** | **124 kB** (6.8 kB out) | **277 kB** (6.8 kB out) |
| at the collector | 341 kB in, 0.64 s of proving | 3.4 MB in, 0.76 s |
| certificate for an outsider, list | 204 kB | 2.01 MB |
| certificate for an outsider, aggregate | 112 kB | 149 kB |

Readings `[INFERRED]`:
- At n = 100 the flat ratify costs nearly twice the 186 kB of v2's signed one-time COMMIT. The reason is the 3.3 kB ML-DSA signature, which is what makes the certificate aggregatable and the keys stateless. One-time hash signatures would bring flat ratify to about 100 kB, but they cannot go into a Dovetail proof.
- At n = 1,000 the collector form costs a tenth of flat ratify, and the MAC'd agreement becomes the larger share of the bytes (128 kB per height, all-to-all).
- A height costs one signature per member however many views it takes.

### 1.6 Accountability

`[INFERRED unless tagged]`

1. **Certified forks convict.** Two certificates with thresholds k and k′ on chains where neither extends the other share at least k + k′ − n signers. Each of them signed two RATIFY messages that break the extension rule. At k = k′ = q that is f + 1 at the minimal roster, and 34 of 100 measured as Dovetail evidence of 215 kB `[READ via AG §1.3]`. This holds for any number of faults, because it counts signers. It is ABC's Thm 2 with the extension rule added. The cross-height form is proved on paper in `atomic-commit.md` §1.3, in a wider form: two certificates of one roster for statements that no valid sequence of blocks contains together, both made after the closing digest that the certificates carry, convict the same intersection, also when both lie on one chain, because an honest member ratifies only what it has executed. Two hand-offs of one epoch, to different rosters or at different digests, are such a pair. Here k and n are those of the epoch: a relying party fixes a rule for k, not a number, because rosters change size, and it follows a hand-off only if the new roster's numbers satisfy 2q − n ≥ f + 1, with n counted from the list of distinct keys and not taken from the hand-off. The count of f + 1 rests on that.
2. **Never an honest member, given durability.** A member whose record is restored from an old backup can ratify a conflicting chain and be convicted (Mallick–Chebolu, CS §7). Kusuma's placement test (ePrint 2026/3395, Prop. 1) gives the slack: with threshold t, b corrupt and d = 2t − n − b, at most d − 1 honest signers may lose their records. At k = q and b = f, d = 1, so **no** honest member may lose its last ratify record, on any replica of its key. At k = 67 of 100 with b = 20 the slack is 13 members. `[READ 2026/3395 §2, Prop. 1; that paper is single-authored and describes itself as predominantly AI-generated]`
3. **Uncertified forks convict nobody.** With more than f Byzantine members, the MAC'd agreement can lead correct members to decide different digests at h. Each then ratifies its own, legitimately. Two such RATIFY messages prove that b > f, which makes them a fork alarm, but they name no culprit: the forensic support of the core is d = 0 (CS §6). Only members who ratified both sides are exposed.
4. **Propagation without sampling.** Every PREPARE at h + 1 carries the certificate for h, or a later one that covers it, so every member sees the certificate its leader built. A member holding a conflicting certificate broadcasts the pair. A certificate assembled in private and never shown is not surfaced; that is Wu's private-fork attack (CS §6), and §3.6 says what the release rule does about it.
5. **Liveness accountability: none.** A silent member is within c, or it is not, and the core produces no evidence either way.
6. **Proof-system break.** With a collector, a Dovetail soundness break forges certificates for outsiders and frames members. The members' own decisions rest on MACs and quorum intersection, so the instance itself stays safe `[READ via AG §4, §8]`.

### 1.7 Which agreement protocol

- **Default: Generic Simplex with 1/3-VA.** It is SMR, not single-shot. It decides in 3δ with a 7Δ view and is already the engine in v2 with Lean safety proofs `[READ via E §0, v2 §2.1]`. Its view-agreement rules ("candidate on f + 1 votes", "ready on 2f + 1 candidates", an exclusion rule between commit and candidate, E Fig. 4 summary) have not been checked against the hybrid budget (§2.3).
- **Forget-IT** (ePrint 2026/355) is single-shot, with O(1) persistent words and at most 9 broadcasts per view. Its model lets crashed processes recover before GST `[READ §3]`. Its view change infers "no decision happened" by intersecting with the deciding quorum, which survives at 3f + 2c + 1 (§2.3). It is the base for the hybrid problem.
- **UAC** (arXiv 2611.41761) is the cleanest one to mechanize at c = 0. It does not adapt to c > 0 (§2.3).
- **Floor-IT** (ePrint 2026/1496) decides in 2δ at n = 5f − 1, so ratified release takes 3δ. It is single-shot; the chained version exists only as a blog post, and view entries are 2Δ apart `[READ via CS §1.1]`.

---

## 2. The gap: signature-free agreement at n ≥ 3f + 2c + 1

### 2.1 The problem

**Problem (d).** n processes communicate over pairwise authenticated channels only: MACs, no transferable authentication. The model is partial synchrony (unknown GST; Δ known; δ actual). The adversary is full-information and may be computationally unbounded. Each process is one of three kinds:
- *Byzantine*: at most f of them.
- *Crashed*: at most c further processes. Each follows the protocol until a time the adversary chooses and then stops forever. A broadcast in progress at the crash may reach any subset of its recipients, and nothing it sent before is retransmitted.
- *Correct*: everyone else. Correct processes may also crash and recover before GST with persistent storage, as in Forget-IT's model.

The roster is n ≥ 3f + 2c + 1. Find a deterministic state-machine-replication protocol (or multi-shot Byzantine agreement whose decided values are hash-linked) with:

- **D1 Agreement.** No two non-Byzantine processes decide different values at one height. This covers crashed processes for decisions they took before crashing.
- **D2 Termination.** After GST, with f Byzantine members and c crashed, every correct process decides every height.
- **D3 External validity.** A decided value satisfies a fixed predicate (it extends the decided parent).
- **D4 Good-case latency 3δ.** This is optimal for every n ≤ 5f + 3c − 2 (Orcaella Thm 51 covers signed protocols too, CS §3). Or the protocol states what it achieves.
- **D5 Bounded views.** View length O(Δ) with a stated constant, and O(1) or O(n) persistent words.
- **D6 A ratifiable decision.** Decision is a local, irrevocable event, so §1's ratify composes over it closed-box.
- *(optional)* **D7 Fast path.** At n = 3f + 2c + k + 1, commit in 2δ when at most ⌊(c + k)/2⌋ processes are faulty. That is Hydrangea's bound, one fault short of tight (CS §3).

### 2.2 What is known

- **c = 0.** Forget-IT and UAC at 3f + 1 (3δ), Generic Simplex 1/3-VA (3δ, SMR), Floor-IT at 5f − 1 (2δ), Quintus at 5f + 1 (CS §1.1).
- **Signed, hybrid.** Hydrangea at 3f + 2c + k + 1 (PKI, signed votes, block certificates of ⌈(n + f + 1)/2⌉, commit quorum 2f + c + 1, timeout certificates n − f − c); Orcaella at 5f + 3c − 1; Hydrozoan and Optimal-Hydrozoan with Lean proofs `[READ via CS §3, §5]`. Clement et al.'s n ≥ 2u + r + 1 bound for u total faults of which r are commission faults is n ≥ 3f + 2c + 1 with u = f + c and r = f.
- **A correction to CS.** CS §1.1 says "nothing found" for signature-free protocols in the hybrid model. **UpRight** (Clement et al., SOSP 2009) already runs Byzantine agreement at exactly n = 2u + r + 1 with MAC authenticators on its request and order paths. It is "safe ... despite r commission failures and any number of omission failures" and live with at most u failures `[WEB: the SOSP paper, §2 and §4 read]`. Its order protocol combines Zyzzyva and Aardvark, and I did not establish whether its view change is signature-free. PBFT's MAC variant (Castro–Liskov, TOCS 2002) is signature-free, view change included, at 3f + 1 `[MEMORY]`. **So the open part is narrower than CS says.** It is a signature-free hybrid protocol *with proofs*: IT-model correctness, permanent crashes, optimal 3δ, and bounded storage. Not the bare existence of a MAC-based hybrid system.

### 2.3 Why the obvious adaptations fail, or need checking

`[INFERRED, from the rules read]`

1. **UAC fails as written.** Its rules are R1 (COMMIT on n − f equal votes), R2 (CAND(x) on n − 2f), and R3 (CAND(⊥) on n − f non-⊥ votes in which no value has n − 2f). Lemma 1 says a correct process never sends COMMIT and CAND for different values. The proof intersects two sets inside one process's own vote array `[READ 2611.41761 §4, Lemma 1]`. Write w for the wait threshold and a for the candidate threshold:
   - COMMIT(x) together with CAND(x′) is excluded only if w + a > n.
   - COMMIT(x) together with CAND(⊥) is excluded only if 2w − n ≥ a.

   Both hold only if w > 2n/3. With w = q = n − f − c that is n > 3f + 3c, which is the fallback roster. The rule infers absence from counts inside one q-set, and in the hybrid model two q-sets overlap in only f + 1 entries.
2. **Forget-IT's absence inference survives.** It concludes "no decision in view V" only from q-sets of VOTE-2 messages, using the fact that any such set meets the deciding quorum in a correct sender carrying the decided lock (lines 57–63) `[READ 2026/355 §4.1.2, §4.2.1]`. In the hybrid model that intersection has 2q − n − f = 1 correct member: exactly enough. Its other thresholds are "f + 1, so one correct" (guard clearing, leader entry, divergent guards) and "q, so f + c + 1 correct of whom f + 1 stay up" (echo cascade, active entry). Both keep their meaning.
3. **Totality under permanent crashes must be rechecked step by step.** Forget-IT assumes crashed processes recover before GST and rebroadcast from persistent memory `[READ §3]`. With permanent crashes, a rule that fires on f + 1 messages gives every correct process the same f + 1 only if those messages came from at least f + c + 1 correct senders. When the trigger is "some correct process saw q", that holds (q − f = f + c + 1). When it is "some correct process saw f + 1", it does not, at 3f + 1 either. Every amplification chain in the proof needs this check.
4. **1/3-VA: not checked.** Its exclusion rule between commit and candidate (E Fig. 4) may have UAC's single-array shape. It is the first thing to check before choosing a base.

### 2.4 Candidate approaches

1. **Hybrid Forget-IT, threshold-parametric.** Replace every "2f + 1" by q and keep every "f + 1". Restate the model with permanent crashes on top of crash-recovery. Re-prove agreement through the identities of §1.1 and totality through item 3 of §2.3. Then lift it to SMR by hash-linked heights, with the extension rule of RATIFY ordering decisions. Most likely to work; the work is in the timing lemmas (the 3δ robust good case, the 7Δ view, leader entry on f + 1 echo-3).
2. **A proof once, over abstract thresholds.** State the protocol over (w, a) with named hypotheses: 2w − n ≥ f + 1; w − f − c ≥ f + 1; w ≤ n − f − c; and, for each threshold a, an exclusion or totality inequality. Prove it once in Lean, and instantiate it at (n − f, f + 1) for 3f + 1 and at (q, f + 1) for the hybrid. This is how the `lean-dag` hybrid arc is organized (CS §8). It turns §2.3 from a hand audit into a check that a hypothesis holds, and it would catch UAC-type failures mechanically.
3. **Hydrangea without signatures.** At the minimal roster, Hydrangea's block-certificate, commit and timeout thresholds are all q (§1.1). An IT version substitutes Forget-IT's acceptance rule (accept a VOTE-2 with lock v only after receiving f + 1 VOTE-1 for v; line 23) for certificate forwarding, and the echo cascade for timeout certificates. The 2δ fast path (D7) would need Floor-IT's certificate refinement, where an equivocating leader's two proposals exclude its vote. That is the harder half.
4. **MAC'd good case, signed bad views.** Keep the agreement MAC'd while views succeed, and sign only timeout and view-change messages, using Hydrangea's signed slow path after a timeout. In the good case that is still one signature per height. The switch between modes is a protocol of its own, so this moves the problem rather than solving it. Listed because it is the pragmatic route if 1–3 stall.

### 2.5 What would have to be proved

For approach 1:

- **Lock uniqueness per view.** From 2q − n ≥ f + 1.
- **Decision visibility.** Every q-set of accepted VOTE-2 messages for the decision view contains the decided lock. From 2q − n − f ≥ 1.
- **Acceptance totality.** A correct member's lock is eventually accepted by every correct member. From q − f − c ≥ f + 1, under permanent crashes.
- **Guard and echo safety.** If v is decided in view V, every correct member enters V + 1 guarding v, by induction over views (Forget-IT §4.2.1, rethresholded).
- **Liveness after GST** with q live correct members: divergent-guard detection completes, and the echo cascade reaches q.
- **Timing.** The 3δ robust good case and the view length, with c crashed members silent from GST on.
- **Storage.** The O(1)-word recovery procedure, with the persistent records RATIFY needs added.
- **SMR lift.** Heights hash-linked; a height's validity waits for its parent's decision.

None of these is in the source as stated, because its model has n = 3f + 1 and no permanent crashes.

### 2.6 The fallback, and its cost

Count crashes as Byzantine: the descriptor sets c = 0 and f′ = ⌊(n − 1)/3⌋ `[RAN core_v3_costs.out, "Fallback"]`:

| Target (f, c) | hybrid n | fallback n | extra | Floor-IT 2δ, counted as Byzantine | Orcaella 2δ, signed |
|---|---|---|---|---|---|
| (10, 4) | 39 | 43 | +4 | 69 | 61 |
| (20, 19) | 99 | 118 | +19 | 194 | 156 |
| (25, 11) | 98 | 109 | +11 | 179 | 157 |
| (200, 199) | 999 | 1,198 | +199 | 1,994 | 1,596 |

At a fixed n the fallback is a different point on the dial, not a weaker one. At n = 100 it tolerates 33 silent and 33 Byzantine members, where the hybrid (20, 19) tolerates 39 silent of which 20 Byzantine. At n = 1,000 it is 333 and 333, against 399 of which 200. The cost is ⌈c/3⌉ fewer silent members tolerated at the same n, or c more members for the same budget. The ratify threshold and the release rules of §3 do not depend on which point is chosen.

**Recommendation.** Ship the core with c = 0 now: 1/3-VA is built and has Lean safety proofs. Pursue (d) by approach 2, which subsumes 1. It is a statement-level Lean task of the kind the hybrid DAG work shows is now cheap.

---

## 3. Sender-chosen finality for release

### 3.1 A release rule

A rule is ρ = (instance I, height or ticket, threshold k, timing T), with q ≤ k ≤ n. The instance's descriptor offers a finite menu of rules. Each member's calendar holds one slot key per (height, rule): one 32 B GGM seed each, or a ticket subtree, so a menu of several rules costs little. A sender seals with construction A to "k of I's members under ρ". Member i releases its key for (h, ρ) when its local gate for T opens:

- **R1, on ratify.** The key goes inside RATIFY(h), after the inner decision at h.
- **R2, after certificate.** The key goes out once member i holds k RATIFY messages on one chain through h. Two ways to send it: a standalone message, which is unsigned because the key is checked against the member's committed calendar; or a field of RATIFY(h + 1), which keeps one signature per height but delays the release when h + 1 stalls.
- **R3, after a horizon.** As R2, once member i has held that certificate for 2Δ\*_ρ with no fork alarm. This is Lewis-Pye and Roughgarden's "strongly finalize" (ePrint 2025/070 §4.1), with Δ\* chosen by the sender, which their §3 allows per party `[READ]`.

Packed-pool keys have their threshold fixed at key generation (v2 §2.5), so a pool offers only the rules it was generated for. Per-member calendars allow any k.

### 3.2 Resiliences by rule

`[RAN core_v3_costs.out, "Release rules"; the R1 and R2 columns are INFERRED from Orcaella v3 Thm 3 and Lemma 6 with this roster substituted]`

Definitions:
- t_S = 2k − n − 1: at most one chain reaches k.
- t_L = n − k: silent members the release tolerates.
- Every k lies on Orcaella's frontier t_S + 2t_L = n − 1 (Lemma 1). Above f, safety is bought only with liveness.

| n, (f, c) | k | t_S | t_L | R1 kept by recovery, b ≤ | R2 kept, b ≤ | sealed before decision, b ≤ |
|---|---|---|---|---|---|---|
| 100, (20, 19) | 61 = q | 21 | 39 | 20 | 21 | 60 |
| | 67 | 33 | 33 | 20 | 33 | 66 |
| | 75 | 49 | 25 | 20 | 49 | 74 |
| | 80 | 59 | 20 | 20 | 59 | 79 |
| 1,000, (200, 199) | 601 = q | 201 | 399 | 200 | 201 | 600 |
| | 667 | 333 | 333 | 200 | 333 | 666 |
| | 750 | 499 | 250 | 200 | 499 | 749 |

R3 under LPR's wrapper: "rollback bounded by 2Δ\* so long as synchrony holds for Δ\* and the adversary is (1 − ρ_L)-bounded" (ePrint 2025/070 §3; Thm 6.1). Here ρ_L = t_L/n, so R3 is never on a rolled-back branch for b ≤ k − 1, if delays around the attack stay under Δ\*. Above that, Thm 6.3 says no protocol bounds rollback at all `[READ]`. The wrapper needs the finality rule to be accountable. k-certificates are (§1.6 item 1).

### 3.3 Why R1 recovers so little with a signature-free core

Orcaella's recovery keeps a post-vote-finalized prefix when 2b < 2k − n − c + m, where m is the number of Byzantine members the fork evidence exposes. The bound is tight (Thm 3 and Thm 4) `[READ]`. Orcaella's base protocol is signed, so every base fork exposes m ≥ f + 1. Here the base is MAC'd and a base fork exposes nobody (§1.6 item 3), so m = 0. The impossibility argument of Thm 4 then applies directly:
- the Byzantine and crashed members send their R1 RATIFY, shares included, only to the opener;
- the members who remain see the same messages whichever branch was opened.

R1 is therefore safe against a split up to t_S, but above f a later recovery may discard the chain it released on. R2 removes this blind spot the way Orcaella's witness round does: a member releases only after storing the certificate, so at least k − b − c live correct members report it during recovery (Lemma 6: kept whenever k > b + c, under synchronous recovery). Under arbitrary delays Lemma 5 needs k + g + |E| > n + b, where g is the restart quorum `[INFERRED substitution]`.

**For senders:** R1 is the fast rule for low-value items and for items whose secrecy only matters until decision. R2 is the default for anything whose exposure on a dropped branch matters. R3 is for items that must survive anything up to k − 1 Byzantine members, at the cost of a horizon.

### 3.4 Fork recovery for this core

`[INFERRED, adapting Orcaella §3.3 and LPR §4]`

- **Fork alarm.** Any two RATIFY messages, from anyone, on conflicting chains. A correct member that sees one stops ratifying, witnessing and releasing in the epoch.
- **Exchange.** Synchronous broadcast of every RATIFY a member holds, and every k-certificate it stored for R2 (Orcaella Lemma 6).
- **Evicted set E.** Members who signed RATIFY on both sides. It may be empty when the fork came from the MAC'd core.
- **Restart genesis G.** The longest reported certificate, then extension by strict plurality of unexposed RATIFY messages.
- **Restart certificate.** g signatures on (e + 1, G, E). It is unique when b − |E| < g, and it can form when g ≤ n − b − c. The descriptor fixes g. With E possibly empty, both conditions hold up to b ≈ (n − c)/2 − 1 for g = ⌈(n − c)/2⌉: 40 at n = 100, c = 19.
- **Partial synchrony.** Orcaella proves its restart tolerates fewer faults without a delay bound (its App. C) `[READ via CS §3]`. LPR's Thm 6.2 says bounded rollback needs Δ\* at all.

### 3.5 Validator changes: a latent-final block is a latent release

Morais's RAI (ePrint 2026/3288) names the hazard. A block is *latent-final* when "its certificate exists in the released signatures, though nobody has assembled it", and a handover that ignores it lets the next committee confirm a conflicting block `[READ §II–III]`. Under R1 a latent-final block is also a latent release: whoever collects the RATIFY messages opens its items. So "a release cannot be rolled back" becomes a handover rule, in RAI's terms `[INFERRED]`:

- **R3 there, the report.** At the end of epoch e each outgoing member's last RATIFY *is* its report, because the extension rule makes it a summary of everything it ratified.
- **R4 there, the checkpoint recipe.** The checkpoint closing e, agreed by the outgoing roster from n − f − c reports, keeps the longest prefix reported by at least f + 1 reporters.
  - Any k-certificate (k ≥ q) meets n − f − c reporters in at least k − f − c ≥ f + 1 members.
  - So at b ≤ f an honest reporter shows every latent-final block.
- **RAI's I1, closure, then holds for release:** no item opened in epoch e is on a block the new epoch can drop.
- **Thresholds still to fit.** RAI's own thresholds (q = N − f − p, recovery lock r = f + p + 1; Table III) are for a signed fast path with p, not for crash faults. Fitting them to (f, c) and to the rule menu is open, and model-checking them the way RAI did is the obvious first test.

### 3.6 What "secrecy fails only when consensus fails" becomes

For an item sealed under ρ = (I, h, k, T) `[INFERRED; S1 is PAPER's undecided_sealed with threshold k]`:

- **S1 Sealed while undecided.** Before any correct member's gate for T opens at h, no correct member has released its share. An item stays sealed against up to k − 1 Byzantine members.
- **S2 One chain.** If b ≤ 2k − n − 1, items under ρ open on at most one chain at h, *whatever the agreement protocol did*. An inner fork above f stalls release rather than splitting it.
- **S3 Survives recovery and handover.**
  - R1: only up to f.
  - R2: up to min(2k − n − 1, k − c − 1), with synchronous recovery.
  - R3: up to k − 1, while delays stay under Δ\*.
  - All three need the handover rule of §3.5.
- **S4 Attributable when broken.** If items under ρ open on two chains, the openers hold two k-certificates that convict at least 2k − n signers. Opening cannot be made to publish them (Wu's private fork, CS §6). Under R2 and R3 the honest members' stored certificates do surface the fork during recovery.

So the slogan becomes: **secrecy fails only when the sender's own finality rule fails**, and each rule states the Byzantine count at which it fails. The instance's base threshold f now matters to a release only through R1's recovery column.

### 3.7 What has to change in PAPER

`[READ Consensus_Coupling.thy, locales bft, bft_release, release_after_decision]`

- The `bft` locale fixes n = 3f + 1 and `card (corrupted st) ≤ f`. Generalize to a parametric n and b, with a crashed set that never equivocates.
- Add a locale `release_after_certificate`. Its hypothesis is uniqueness of k-certificates (b ≤ 2k − n − 1) instead of the agreement of the inner protocol. S2 is then a theorem about RATIFY alone, independent of the inner protocol, and it is cheap: quorum intersection over signer sets.
- Rule (a)'s locale with `decided` read as "ratified by j" gives R1.

---

## 4. Any Friend of Yours: participant-chosen quorums

### 4.1 Where it fits

AFoY (ePrint 2026/2937) gives asynchronous validated reliable broadcast, binary agreement, agreement on a core set, and SMR over quorums each process declares for itself. There is no global threshold, no dealer and no bound on Sybil identities. Guarantees are graded by *depth*: a correct process with a quorum whose members all have depth d − 1 has depth d. They hold given universal kernel depth five `[READ §1–2, Def. 2, Def. 10, conclusion]`. In pqois `[INFERRED]`:

- **Not inside an instance.** An instance has a known roster. AFoY is asynchronous and randomized, and it runs many sub-protocols per decision; it cannot compete with 3δ.
- **Between parties who share no instance.** v2 §7 claim 1 (strangers with no common authority have no atomic step) is exactly AFoY's setting. It is the principled form of OP (a)'s arbiter-free variant and of OP (b)'s relying-party question: each party gets agreement to the extent its own declared quorums match the actual failures. Nobody chooses a global set.
- **Safety rests on a global condition no process can check** (eventually consistent quorum system, Def. 10). That is the price of having no global set, and it should be stated in any pqois use.

### 4.2 Can the released-key beacon be its coin

AFoY's coin (§9) sums VSS secrets dealt by the processes in a graded-gather common core. It is secure if one correct dealer is in the core, and the VSS uses bitwise ElGamal and Pedersen commitments, so it is not post-quantum. The coin sits on the **safety** path. Binary agreement (Alg. 9) expands grades by proxcensus and decides by comparing them with the coin, and Thm 6 bounds disagreement by the probability that the coin lands near a grade fixed before the coin starts `[READ §9–10, Def. 14, Alg. 9, Thm 6]`.

**The beacon.** Let β_h = H(the pool key of slot h), released by instance I after deciding h.
- *Unbiasable by withholding*, because the key is unique: one jointly generated key reconstructed from any threshold of shares.
- *Unpredictable* to coalitions of at most f members of I (PK's secrecy bound).
- *Live* only when pool release is live: 95 of 100 members must be present under f wrong votes (v2 §2.5).

Using β as AFoY's coin needs two things `[INFERRED]`:
1. **Binding the beacon height to protocol progress.** The coin for invocation j must be a beacon value released after the first correct process fixed its grade. In asynchrony that means I must order grade commitments and release β only at a height that includes commitments from a set that is a kernel for every correct process. So I must evaluate AFoY's local-trust predicates.
2. **Accepting I on everyone's safety path.** If I is captured or predictable, AFoY's agreement fails for everyone. That is the global anchor AFoY exists to remove. An any-trust combination, coin = H(β_{I₁} ‖ … ‖ β_{I_m}), is unpredictable if any one I_j holds, and live only if all of them release. The set {I_j} must be common to the deployment, so it belongs in the deployment's descriptor. A participant who credits none of them has no guarantee.

**Verdict.** The beacon is a usable stopgap for a deployment whose participants all name the same beacon instances anyway. The fix that keeps AFoY's locality is a post-quantum VSS inside the coin, replacing the ElGamal and Pedersen dealing: a lattice verifiable encryption of shares, or an IT VSS over private channels using local quorums. That is a research item. It is the coin half of OP (c)'s missing post-quantum primitives.

### 4.3 One declaration for agreement and for sealing

A quorum system Q_i is a monotone formula: OR over Q ∈ Q_i of AND over p ∈ Q. Construction A encrypts to monotone formulas over authorities (v2 §2.5). So a participant's declaration Q_i *is* a sealing policy Γ_i = ⋁_{Q ∈ Q_i} ⋀_{p ∈ Q} atom(p, event) `[INFERRED]`. The conditions then line up with AFoY's:

| For pᵢ's sealed item | Holds when | AFoY's name for the condition |
|---|---|---|
| opens only after the event | no Q ∈ Q_i lies inside the faulty set | every quorum of pᵢ has a correct member |
| eventually opens | some Q ∈ Q_i is all correct and live | pᵢ has depth ≥ 1 |
| opens only for the agreed outcome | every Q ∈ Q_i contains a member of depth ≥ sd, since only those are bound by agreement | the certified-depth property of Def. 10 |

So the same declaration can drive both. Under it, "secrecy fails only when consensus fails" becomes "secrecy fails only when pᵢ's own trust fails". Cost: construction A's envelope is linear in the authorities named, and a DNF over many quorums is not. Declarations should be threshold-shaped (k of S, nested), which both AFoY's examples and construction A express compactly.

---

## 5. What this changes in v2 and in the open problems

- **v2 §0 item 1 and §2.1.** The instance runs a signature-free core plus RATIFY. "Votes are MAC'd or one-time hash signatures" becomes "agreement is MAC'd; RATIFY is the only signature". The fault budget n ≥ 3f + 2c + 1 holds for RATIFY and the release rules, but the core needs c = 0 until (d) is solved (§2.6).
- **v2 §2.2.** Rule (b) (the share on the locked vote) and the round-key layer leave the core; they remain for signed-vote Tendermint instances. Release is R1, R2 or R3, chosen by the sender (§3).
- **v2 §2.1 "Open".** "A forensic theorem for the ratify step" becomes §1.6 item 1 with the extension rule: one theorem, quorum intersection over signer sets. "Durable vote records" becomes a single durable record per member, with zero slack at k = q (§1.6 item 2).
- **v2 §5 build order.** Item 3 (the ratify step) moves to first, since the release and the accountability of every instance rest on it. Then come the `release_after_certificate` locale (§3.7), then (d) by approach 2 (§2.4).
- **v2 §7.** Claim 4 ("the ratify step makes conflicting certified histories accountable") is sharpened by §1.6 item 3: uncertified forks of the MAC'd core convict nobody, and with them Orcaella-style recovery has m = 0.
- **OP (d), added.** §2.1 is its statement.
- **OP (a).** The arbiter's certificates are k-certificates, so a party can demand a higher k from an arbiter it trusts less. AFoY is the candidate for the arbiter-free variant (§4.1).
- **OP (c).** The post-quantum VSS for AFoY's coin (§4.2) is a sibling of the post-quantum shuffle problem: both are dealing problems without discrete logarithms.

---

## 6. Claims in this file that most need scrutiny

1. **"Hybrid Forget-IT works by rethresholding."** §2.3 item 2 checks the absence inference and the thresholds, not the timing lemmas or totality under permanent crashes. A failure like UAC's Lemma 1 could hide in a lemma I did not read (App. A).
2. **"R1 recovers nothing above f with an IT core."** This is Orcaella's Thm 4 with m = 0 substituted. Thm 4 is stated for base protocols that "privately assemble base certificates". With no base certificates, the premise needs restating before the conclusion is borrowed.
3. **"UpRight is signature-free on the order path."** I read its §2 and §4 opening only. Its order protocol inherits Zyzzyva and Aardvark, which use signatures in places `[MEMORY]`. If its view change signs, the correction in §2.2 shrinks to "MAC-heavy".
4. **The R2 piggyback.** Carrying R2 shares in RATIFY(h + 1) makes h's release wait for h + 1's decision. Under a stalled h + 1 the standalone share must still go out, and the two paths must not release twice under different gates.
5. **The handover recipe of §3.5** is arithmetic on RAI's invariants with this roster substituted. RAI's thresholds involve a fast-path p, not c, and its safety proof is relative to abstract services.
6. **Byte counts** use a guessed 64 B MAC'd message and a 32 B share, and exclude data dissemination, which dominates at any real payload.

---

## 7. What I read, and what I did not

**Read in this lane:**
- Forget-IT (2026/355): §3 model, §4.1 pseudocode (Alg. 1, all three parts), §4.2 proof sketch, Thms 2–3. Not App. A.
- UAC (2611.41761): §3 model, §4 rules R1–R3, Lemma 1. Not §5–6 or App. B.
- ABC++ (2025/1277): §4 (Alg. 2–3, Module 2, Thm 2), §5 (Module 3, Alg. 4, Thm 3), §6 Alg. 5.
- Orcaella v3 (2607.04789): abstract, §1, §2 model, Def. 2, Lemma 1, §3 (Thms 3–4, Lemmas 5–6), §4 opening.
- Lewis-Pye–Roughgarden (2025/070): abstract, §1, §3 rollback definitions, §4.1, Thms 6.1–6.3 statements.
- Kusuma (2026/3395): §1–2.1, Prop. 1.
- Morais (2026/3288): §I–IV, Tables I–III.
- Any Friend of Yours (2026/2937): §1–2, Defs. 2, 10, 11, 14, 15, §9 opening, §10 with Alg. 9 and Thm 6, conclusion.
- UpRight: §2, §4 opening.
- PAPER's `Consensus_Coupling.thy`: locales and the theorems of rules (a) and (b).
- Sibling files: AG §0–4, v2 whole, OP whole, CS §1, §3, §6–7, §9–11, E's summary rows.

**Not read:**
- Floor-IT and Hydrangea themselves (taken via CS).
- The Generic Simplex 1/3-VA rules in full (§2.3 item 4).
- Dovetail beyond AG.
- Orcaella App. C.
- AFoY §3–8 and its appendices.
- RAI's proofs and its TLA+ models.
- Zyzzyva's and Aardvark's view-change authentication.

---

## Files

- `scripts/v3/core_v3_costs.py`, `scripts/v3/core_v3_costs.out`: bytes per height, latencies, the release-rule table, the fallback rosters and the roster identities.
