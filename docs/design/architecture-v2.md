# pqois v2: many classical instances, composed

2026-12-21. Design lane. This file rebuilds pqois around the primitives that now exist in the pqtr repository and in `aggregation.md`. It replaces the three-way comparison of `architectures.md` (A, B, C) as the working design; that file stays as the record of how we got here. Sampling is out: `retired-sampling.md` says what of `committees.md` and `thresholds-and-overlap.md` is withdrawn and what is kept. The three research problems this design leaves open are stated in `open-problems.md`.

**Standing positions this design takes as fixed** (ember, 2026-12-21):
- The classical standard: safety against f < n/3 Byzantine members of each agreeing set, crash faults tolerated on top, every member counted. Nothing sampled.
- No staking of $DREGG.
- Anti-totalizing: trust is chosen by the participant, from a web of trust up to a quorum; AIs and humans are participants under the same formats; legacy institutions are one more kind of authority.
- Early negatives test crude versions.

**Tags.** `[READ x]`: I read it in this lane, at the place named. `[READ via X]`: a sibling file or pqtr report says so, with its own tag, and I did not reopen the source. `[RAN x]`: output of a script in `scripts/v2/`, or a measurement reported as RAN by the file named (then written `[RAN via X]`). `[WEB]`: a page fetched in this lane. `[MEMORY]`: from recall, unchecked. `[INFERRED]`: my reasoning, checked by nobody.

**Sources by short name.** PT = `participant-trust.md`; AG = `aggregation.md`; TR = `timed-release.md`; LIM = `limits.md`. In the pqtr repository: PAPER = `papers/consensus-release/` (draft and `OUTLINE-NOTES.md`); RK = `docs/reports/pqtr-roundkey.md`; A1, A2 = `docs/reports/pqtr-a.md`, `pqtr-a-2.md`; TK = `docs/reports/pqtr-tickets.md`; EF = `research/ef-mempool-a/REPORT.md`; PK = `docs/reports/pqtr-mpc-pk.md`; SO = `research/silent-ole-keygen/REPORT.md`; BS = `research/bitslot-keygen/REPORT.md`; TSKE = `docs/reports/pqtr-tske.md`; FR = `research/function-release/REPORT.md` and `research/function-release-rs/REPORT.md`; C1 = `docs/reports/pqtr-c1-v2.md`; NM = `research/c1-nonce-matrix/REPORT.md`; EB = `research/ef-beyond/REPORT.md`. L-numbers are the consensus-release lane reports.

---

## 0. The design in one page

`[INFERRED, each point argued below]`

1. **The unit is a classical BFT instance.** A roster of n members, n ≥ 3f + 2c + 1 (f Byzantine, c crashed on top), quorum q = n − f − c, running a Simplex- or Tendermint-family protocol. Every member is counted on every decision. An instance can be four friends, a venue's thirty operators or a hundred-member chain. Nothing below this level is probabilistic except the cryptography.
2. **Every instance releases after deciding, and the release is proved.** A sealed item opens only once the instance's decision on it is final, by the rule PAPER proves in Isabelle for a Tendermint model and composes with the random-oracle release game into one bound. The two-layer round key (RK) lets the share ride on the precommit without the six-round exposure that sinks height-only keys.
3. **Scale comes from composition, never from sampling.** Instances do not get bigger to serve more users; there get to be more of them. They connect through receipts, cuts and resolution lanes carried as signer-naming certificates: a list of signatures inside a small instance, one Dovetail aggregate over the quorums of many instances where certificates travel (AG §5). Every certificate still names every signer, so forensics survive.
4. **Cross-instance steps go through one arbiter lane per step.** A step that touches several instances is an atomic commit: locks in each, one decision at an arbiter instance all parties accept, apply in each. Atomic among the safe participants when the arbiter is safe, or one arbiter of a chain; what an unsafe instance can still do is in `atomic-commit.md` §3.5.
5. **Sealing is a policy the sender writes.** Construction A encrypts to a monotone formula over authorities, which never coordinate. The authorities range from the sender's friends to a large instance's chain-owned pool of jointly generated ML-KEM keys, the widest authority on offer: 1,088 B to seal to it, 4.5 kB per validator to make one key at n = 100, 943 B at n = 2000, a 9-byte vote to open it (PK). A pool atom is one atom among others, not the system's key.
6. **Tickets give non-inclusion privacy.** A sender seals to a ticket, not to a slot; a ticket that was not included is never opened, even after every member is corrupted (TK). The Ethereum mapping shows the same machinery serving a foreign chain's mempool (EF).
7. **Markets are native and release only a function.** A venue instance clears sealed orders and releases the clearing price, nothing about volume or depth (FR). The venue is an instance, its freeze is a lane, its price certificate is a receipt.
8. **Holders keep their own state.** A sovereign cell is a hash chain of steps whose uniqueness its chosen witnesses attest (PT §4). Witnesses are authorities; an instance is one kind of witness.
9. **Membership is each instance's business.** Who sits in an instance is decided by the instance's own rule, and whether to credit it is decided by each relying party. No global set, no global Sybil measure, no stake. Whether anything stronger is possible is open problem (b).
10. **The anonymity layer needs a fair post-quantum shuffle,** which the literature does not have at the classical standard with linear work and low latency. Admission keys shuffled once per epoch by the widest instance are the near-term form; open problem (c) is the general one.

What it gives up: a global state root, global atomic composability, uniform security, a single anonymity set, and a light client that trusts nothing it did not choose. §6 lists these with what each costs to buy back.

---

## 1. What changed since `architectures.md`

| `architectures.md` said | v2 says | Why |
|---|---|---|
| Three candidates: one set (A), a base under instances (B), recursion with sampling (C) | One shape: instances, each a classical BFT set, composed by certificates and lanes. A is the case of one large instance; B is the case where everyone names the same arbiter; C-fed is a way instances relate; C-mesh is withdrawn | ember's standard rules out sampled assemblies as authorities; PT showed B's interface works without B's privileged base `[READ PT §7.1]` |
| Subquadratic agreement needs sampling, private lotteries or a static adversary | Inside an instance, nothing subquadratic is needed: instances are small. Where certificates travel, a signer-naming aggregate gives O(n) messages with every member counted (AG §2) | AG: Dovetail is the "succinct proofs over sets of signatures" escape, with no sampling, no VRF and no static adversary `[READ via AG §0 item 1]` |
| Construction A is the default for small groups; jointly held keys belong to slow-changing sets | Unchanged, and now measured: a packed pool at n = 100–2000 costs under 5 kB per validator per key (PK) | PK `[READ PK §0]` |
| Release rests on an unproved COMMIT lemma | Release after decision is proved for a Tendermint model with the random-oracle game; the Simplex instantiation and the vote-riding rule are not | PAPER Theorem 7 `[READ via PAPER OUTLINE-NOTES §4]` |
| Membership: a variable (R4) with seven options | Per instance and per relying party; the global question is open problem (b) | ember, no staking; Douceur (`open-problems.md` §B) |
| Anonymity: tiers (relay chain, threshold shuffle, any-trust chains of 26–69 sampled hops) | Sampled any-trust chains withdrawn; the threshold shuffle among an instance's validators is the classical form, and its cost is open problem (c) | `retired-sampling.md` |

---

## 2. The pieces

Each piece is given as: what it is, what is built, what is proved, what is open, what it costs. "Built" means code with tests in pqtr or a measurement in AG; "proved" means a machine-checked statement; anything else is open.

### 2.1 The instance

**What.** A roster with a descriptor (PT §1.1: keys, decision rule, succession rule, evidence rules, declared failure domains), running a Simplex-family protocol (Generic Simplex with 1/3-VA as in minidregg) or Tendermint. The instance orders items, keeps its own state, signs its decisions, and releases on them.

**Fault budget.** With crash faults on top, n ≥ 3f + 2c + 1 and q = n − f − c. Two quorums meet in at least f + 1 members, so safety holds against f Byzantine; q members remain when f Byzantine and c crashed members are silent, so liveness holds against f + c silent. At a fixed n each Byzantine member given up buys one and a half crashed ones `[RAN scripts/v2/instance_params.out]`:

| n | (f, c) choices | q | silent members tolerated |
|---|---|---|---|
| 4 | (1, 0) or (0, 1) | 3 | 1 |
| 31 | (10, 0), (7, 4), (4, 8), (0, 14) | 21, 20, 19, 17 | 10, 11, 12, 14 |
| 100 | (33, 0), (25, 11), (20, 19), (0, 49) | 67, 64, 61, 51 | 33, 36, 39, 49 |
| 1,000 | (333, 0), (250, 124), (200, 199) | 667, 626, 601 | 333, 374, 399 |

So "f < n/3 with crashes on top" is a dial an instance sets in its descriptor, not two guarantees at once: at n = 100 an instance can take f = 20 Byzantine and 19 crashed together, or f = 33 and none crashed. ember's remark about Solana is the observation that one deployed protocol fixed a point on a similar dial; v2 leaves the point to each instance.

**Signed messages.** Votes on the agreement path are MAC-authenticated or one-time hash signatures (architectures.md §1.1). Every decision gets a transferable certificate: either the COMMIT/precommit quorum signed, or the ratify step of AG §4 (each member signs one statement per height that must extend its previous ratification; q of them make the certificate). The ratify step makes any two conflicting certified histories convict at least f + 1 signers with no witness and no view logic `[READ via AG §4; the statement is not proved]`.

**Built.** minidregg's Generic Simplex engine and its Lean safety proofs, per committee for n ≥ 3f + 1 `[READ via architectures.md §1.2]`; its joint-decision files (participant side of a cross-domain decision) `[READ via LIM §2]`; pqtr-tske's Tendermint harness with release and round keys (RK).

**Proved.** Safety of Generic Simplex per committee (Lean, minidregg) `[READ via architectures.md §1.2]`. Agreement and locking for the Tendermint model, every f (Isabelle, `tm_agreement`, `tm_locking`) `[READ via PAPER OUTLINE-NOTES §4]`.

**Open.** Liveness of the Lean engine ("proved for no roster size") `[READ via architectures.md §1.6]`; the crash-on-top parameterization in either proof (both are stated for n ≥ 3f + 1); a forensic theorem for the ratify step; durable vote records before release (the fsync ruling) `[READ via LIM §9]`.

**Costs.** Generic Simplex sends at most 13·n·(n−1) messages per view; with one-time signatures on COMMIT, 55 kB per validator per block at n = 30 and 186 kB at n = 100, inbound `[RAN via architectures.md §1.5]`. The certificate an outsider checks: a list of 21 signatures at n = 31 (51–69 kB), an aggregate of 106–117 kB above about n = 110–170 `[RAN via AG §1, §5.2]`.

### 2.2 Release after decision, with the two-layer round key

**What.** Items sealed to an instance's (height, outcome) slot open only after the instance has decided. Two rules, both from L19 §2.1 `[READ via PAPER]`:
- *(a) release after decision*: a member posts its share once it has decided. Always safe.
- *(b) release on the locked vote*: the share rides on the precommit, which saves a message delay and the release signature. Safe only if the binding names the round, because in Tendermint six rounds of relocking let the adversary collect every honest share of a slot whose value then loses `[READ via PAPER, Table 1 and Theorem 6]`.

RK makes (b) safe: each non-nil precommit of round r carries the member's slot shares sealed under a per-round key, plus its round seed; any 2f + 1 seeds of one round open that round's layers. The six-round execution leaves the losing slot sealed (`TooFew { valid: 2, need: 5 }` at n = 7) `[RAN via RK §0 item 2]`, and with one seed per height the same schedule opens it `[RAN via RK §0 item 3]`.

**Built.** Release after decision: pqtr-tske, pqtr-mpc and pqtr-sched all have it. The round-key layer: pqtr-tske (`roundkey.rs`, `bft.rs`), 13 tests, mutation runs `[READ RK §1]`.

**Proved** `[READ via PAPER OUTLINE-NOTES §4]`:
- Theorem 2: the release game's advantage equals M times IND-CCA advantage, exactly (`release_exact`).
- Rule (a) and rule (b) exposure statements in abstract consensus locales (`undecided_sealed`, `conflicting_decision_seals`, `locked_vote_exposure`); the Tendermint model instantiates both locales for every f.
- Theorem 7: for the Tendermint model, release after decision is composed with the random-oracle release game into one bound (`tendermint_sealed_while_undecided`, `tendermint_sealed_once_decided_otherwise`). This is the end-to-end statement.
- Theorem 8: adaptive security of the key generation's core session, by perfect simulation (`adaptive_keygen_secure`).

**Open.**
- Theorems 7 and 8 are not composed with each other: no single statement covers "keys generated by the protocol, then released by the consensus" `[READ via PAPER pending item 6]`.
- Rule (b), and so the round-key layer, is proved at the consensus level only and not lifted to the random-oracle model; RK's own privacy argument for its hash-based sharing is unproved `[READ RK §0 item 10]`.
- The Simplex instantiation of the locales. The locale for rule (a) needs only agreement over decisions taken while honest, which Generic Simplex has in Lean; stating it in Isabelle against a Simplex model, or proving the locale's hypothesis in Lean, is the missing step `[INFERRED]`.
- The KEM in the proofs is abstract (an ML-KEM-768-shaped instance exists for §4.2's statements only), key recovery and non-termination terms are not bounded, and the key generation's Δ-erasure rule is an assumption `[READ via PAPER Revision 2]`.

**What "sealed" means under (b).** f + 1 honest precommits in one round plus the f corrupt seeds open that round's layers; the value is then the only one that can be decided, though no honest member need have decided yet `[READ RK §0 item 8]`. A relying party that needs "not before any honest decision" uses rule (a).

**Costs** `[RAN via RK §0 item 5, item 6]`:

| | n = 100 | n = 2000 |
|---|---|---|
| precommit with layer | 8,437 B | 44,242 B |
| bare precommit plus a signed release after decision | 9,525 B | 9,525 B |
| pads handed to each other member ahead of time, per 1,024 rounds | 3.3 MB | 66.5 MB |

The fast path wins on bytes up to about 155 members and costs a pairwise pad exchange that grows with n; at the instance sizes v2 expects (4 to a few hundred) it is affordable. Above that, rule (a) with an aggregate release certificate is the form `[INFERRED]`.

### 2.3 Composition: receipts, cuts and lanes as signer-naming certificates

**What.** Three objects connect instances `[READ via AG §5.1]`:
- a **receipt**: a leaf, its path to a head, and the instance's certificate for that head (about 0.8 kB plus the certificate, which every receipt at that head shares);
- a **cut**: for a set of instances, each one's certified head; as one aggregate, a single proof over every (key, head) record;
- a **resolution**: an arbiter instance's certified statement that a lane resolved to an outcome.

Anyone holding an instance's descriptor can check its certificates. Nothing is sent between the validators of different instances; certificates are relayed by whoever needs them.

**Which certificate format where** `[RAN via AG §1.3, §5.2, §5.3]`:

| Object | Format | Size |
|---|---|---|
| One instance of 4–64 members, read by one party | list of q ML-DSA or one-time signatures | 7–142 kB; checks in under a millisecond with no proof system |
| One instance of 100–1,000 members | one Dovetail aggregate | 106–109 kB; proved in 0.6–0.8 s on cloud cores at n = 1,000; 60–120 ms to check |
| Cut over 100 instances of 31 | one aggregate | 111.6 kB against 6.95 MB of lists, proved in 0.96 s (measured) |
| Cut over 1,000 instances of 31 | one aggregate | 198 kB against 50.9 MB (model); the verifier must hold 40.7 MB of keys |
| Two conflicting certificates of one instance | two aggregates | 215 kB convicting f + 1 = 34 at n = 100 (measured) |

**Why this is not sampling.** A cut proof aggregates the quorums each instance already formed; every coordinate is a full classical quorum of its own instance. The aggregator is any party holding the lists: it can omit an instance and cannot invent a head `[READ via AG §5.3]`. If every instance is safe, valid cuts form a lattice (the later head per instance), so readers get consistent snapshots with no agreement on cuts `[READ via AG §5.3]`.

**Built.** Nothing in a crate. AG ran Dovetail's released code on certificate-shaped inputs: quorum, timeout and conflicting certificates, and cuts of 100 × 31 and 1,000 × 4, with tamper controls `[READ via AG §1.3]`.

**Proved.** Nothing of ours. Dovetail's knowledge soundness is proved in the classical random-oracle model under Module-SIS `[READ via AG §1.1]`.

**Open.**
- Hand-offs: a verifier needs every roster change since a descriptor it trusts; without recursion that is one certificate per hand-off, and keys dominate (240 MB as lists, 30 MB as aggregates for 100 hand-offs at n = 1,000) `[RAN via AG §5.5]`. ML-DSA is not forward secure, so an old roster can sign an alternative history; one-time hash trees with erased leaves are, which is a point for hash-based votes at this one joint `[READ via AG §5.5]`.
- Cuts do not merge: two cut proofs cannot be combined without the raw signatures `[READ via AG §5.3]`.
- A break of the proof system forges certificates for everything at once and frames honest validators; the defences (self-audit of every certificate naming you; penalties only on raw signatures or undenied aggregates) detect and do not prevent `[READ via AG §6.2, §8]`.
- Dovetail does not support FIPS 204 context strings, so domain separation must move into the signed bytes `[READ via AG §1.1]`.

**Costs.** Per cross-instance transaction, with lists for small instances and an aggregate per arbiter block: 3.1 kB for the arbiter to check when 100 receipts share a head at k = 2 participants of 31 members, 141 kB when none share; participants check 1.5–70 kB for R's receipt `[RAN via AG §5.4]`, and for commit the k − 1 other lock receipts as well. Sharing a head matters more than the certificate format.

### 2.4 Cross-instance atomic steps

**What.** The protocol of AG §5.4, which is PT §4.5 with instances in place of individuals `[READ via AG §5.4]`:
1. *Found*: the parties fix an arbiter instance R, a lane, outcomes {commit, fail}, a deadline in R's time, and the participant instances' descriptors. R certifies the founding record.
2. *Lock*: each participant instance orders a lock on its object that fixes the successor under each outcome.
3. *Resolve*: anyone relays the lock receipts to R; R orders commit, or fail at the deadline.
4. *Apply*: each participant orders the outcome on presentation of R's receipt and, for commit, of every participant's lock receipt, which it checks itself. An unsafe R then cannot make anyone commit against a missing lock. (Corrected 2026-12-22, `atomic-commit.md` §3.2.)

Release attaches directly: an item sealed to R's commit atom opens only if R commits, and the fail branch's key is erased (A2's branch sealing) `[READ via PT §4.6]`. An unsafe R can open it and certify fail, so the default is to seal to the paying instance's own statement that it applied commit (`atomic-commit.md` §2.6). That is sealed delivery with proof of delivery.

**Proved.** On paper, for one arbiter and for a chain: agreement with one safe arbiter, validity with none, termination with all live, and the exact trade-off between the two (`atomic-commit.md`, `../../papers/atomic-commit/`). Checked on an exhaustive small model. Nothing is machine-checked. **Built.** minidregg's joint-decision files cover the participant side for domains inside one system `[READ via LIM §2]`; pqtr-sched's `Resolver` is the lane `[READ via A2]`.

**Open.** Machine-checked proofs, evidence across a roster change, and a run over real instances. What is left of open problem (a).

### 2.5 Sealing as participant-chosen policy

**What.** The sender writes a monotone formula Γ over atoms (authority, event) and encrypts to it with construction A. Each authority publishes a committed calendar of ML-KEM keys (or holds one jointly generated key per slot) and releases a slot's key once, when its own evidence rule admits the event. Authorities never coordinate; the ciphertext is linear in the number of authorities the sender names, and a large instance holding a joint key counts as one `[READ via PT §0 item 9; A1 summary]`.

**The authorities a sender can name,** narrowest to widest:

| Authority | Key form | Sealing cost to it | Secrecy against | Built |
|---|---|---|---|---|
| a single party (a friend, a notary, a court's key) | per-operator calendar (construction A) | 1,120 B per wrap | the party | yes (pqtr-sched) |
| a small instance of k members | k per-operator calendars, threshold t of k | 1,120·k B: 4.5 / 18 / 34 kB at k = 4 / 16 / 30 | t − 1 members, exactly, any t the sender picks | yes `[RAN via architectures.md §2.6; A1]` |
| a large instance (n = 100–2000), packed pool | one jointly generated ML-KEM-768 key per slot | 1,088 B | f members today (see below) | yes (PK) |
| the same, 2f-private generation | as above | 1,088 B | 2f members | prototypes only (SO, BS, TSKE) |
| an identity label nobody registered (C1) | threshold IBE | 70–74 kB, flat in n | f, 2f in a design | yes, with open items (C1, NM) |
| a clock | an authority's calendar entry for a height | as its row above | as its row above | yes (TR §6) |

**The chain-owned pool, honestly.** PK generates keys in packed batches: at n = 100 and 96 keys a session, 4,514 B sent per validator per key, 25.3 kB of chain data per key downloaded by every validator, a 144-byte vote to release; at n = 2000 and 1,536 keys, 943 B, 28.0 kB and 9 B `[RAN via PK §0]`. In the unpacked protocol every generated key is validated and used by an independent ML-KEM implementation `[READ via PAPER §5 row "Every generated key validated"]`; PK's release tests check each packed key with `KeyValid` `[READ PK §0 item 2]`. Three properties limit what the pool atom means today:
1. **Secrecy is f, not 2f.** The stored blocks have degree D_s = f + ℓ_s − 1, so a coalition of f learns nothing and f + ℓ_s shares (41 at n = 100) open a key silently `[READ PK §1]`. The release quorum is far above that. The 2f-private routes are prototypes: silent-OLE generation is 2f-private at 33.7 kB per committee member per key with its seed generation stubbed by a trusted dealer and a product check whose soundness is 2/3329 per attempt `[READ SO §0]`; bit-slot generation is 2f-private and runs, at 2.88 MB per validator per unbatched key at n = 100, 80% of it signatures `[READ BS]`; TSKE is 2f-private up to n = 105 with a 2.6–2.8 kB ciphertext and refuses larger n `[READ TSKE, cold-audit section]`.
2. **Release liveness under f wrong votes needs almost everyone present.** List decoding needs (m − f)² > m·D_s among the m votes present: 95 of 100, 1,891 of 2,000. With f wrong votes and more than 5 of 100 silent, release fails and names nobody `[READ PK §5.4, §7 item 6]`. That is below the classical standard for liveness; salted release anchors would remove the limit and were not chosen.
3. **Nothing about the packed protocol is proved**, and it has not had a cold audit `[READ via PAPER pending item 5]`.

So the pool is the widest authority and the cheapest atom to seal to, and a careful sender ANDs it with something else. The design should not lean on it as "the chain's key" until items 1 and 2 close `[INFERRED]`.

**Built.** Construction A with policies over several rosters, evidence for every bad release, 26 tests, 9 mechanism mutations killed `[READ A1 summary]`; resolution lanes, recipient release, branch sealing and linear release `[READ A2]`; the packed pool (PK); C1 v2 (C1).

**Proved.** The release theorem (Theorem 2) is for an abstract KEM at the slot level and covers pool keys; nothing about construction A's multi-authority envelope is proved `[INFERRED from PAPER pending item 15, which leaves construction A to a later paper]`.

**Open.** Proofs for construction A; C1's two Prep liveness gaps under partial synchrony and its unproved dealing-noise bound `[READ C1 §0]`; C1″'s Hint-RLWE hole `[READ NM §0 item 6]`; a compact wrap (RPW: 1.9 kB at N = 128 under a ramp with privacy t − 16, being built as SRPW) `[READ EB §0]`.

**Timed release.** Deadlines are authorities on a clock: an atom clock(R, D) released by R's calendar at height D. No time-lock puzzle is fair to ordinary hardware; the recommended fallback form is AllOf(S) OR (t′-of-S AND clock(R, D)) `[READ TR §0 items 6–7]`.

### 2.6 Tickets for non-inclusion privacy

**What.** A ticketed tag has 2^bits keys per member under the tag's node of the member's GGM tree. A sender reserves a ticket and seals to that ticket's keys; a member releases the minimal set of tree nodes covering the tickets the finalized block lists, then erases the lane. A sealed order that was left out stays sealed after every member is corrupted `[RAN via TK summary]`.

**Built.** pqtr-sched ticketed tags, 16 new tests, 29 mechanism mutations killed, wire format checked against an independent Python implementation `[READ TK summary]`. The Ethereum mapping (EF): the same flow as Herold's sketch, step for step, 18 tests, with three ways to bind a ticket to its block rather than its slot. One of them delivers keys privately: each member derives a key for the ticket itself and hands it to the sender, signed, before the ticket lands, so the fetch is off the critical path and a losing twin block opens nothing `[READ EF §2.4]`.

**Proved.** Nothing.

**Open.** The anonymity layer around tickets (unlinkable admission keys, anonymous reservation, private key fetch) `[READ TK summary "Not built"]`; fetch privacy in the per-ticket variant (each member learns the ticket hash and the requester's address) `[READ EF §2.4]`.

**Costs** `[RAN via TK, EF §3.2]`: a release cover of 192 B per member for a prefix of 1,024 included tickets in 4,096; 82.5 kB per member for a random set of that size; ciphertext linear in the committee, 143.6 kB at N = 128 with ML-KEM-768 wraps; a per-ticket key stamp 4,671 B; a pad release 32 B per member per ticket.

### 2.7 Function-release venues as native markets

**What.** A venue is an instance that holds sealed orders until a freeze lane resolves, then releases only the clearing price p* (the least equilibrium price of a book of positive dots), with fills delivered privately to their owners `[READ FR §0]`. The public learns p*, the number of orders and which were rejected; not volume, side or depth, even with f validators and a trader in the batch colluding (checked exactly at toy size) `[RAN via FR §0]`.

**Thresholds.** 34 of 100 validators can read every order of a batch, 34 wrong posts can change an opened value, 34 silent stop a batch: the price of decoding with error correction and no verifiable shares, below plain sealed release's 67 `[READ FR §0]`.

**Built.** Python model with exact checks at toy size; Rust simulator, 28 tests, 33 wrong or silent posts of 100 leave every decoded value unchanged `[READ FR-rs summary]`.

**Proved.** Nothing; the preprocessing is a trusted dealer in the Python prototype and checked in the Rust one, with private delivery, broadcast, ticket adjudication and beacons ideal `[READ FR-rs summary]`.

**Open.** Function release needs ticketed lanes to close an equivocation hole (an owner dealing two polynomials) `[READ FR §0, found item 2]`; a proof; the order size.

**Costs** at n = 100, 256 levels, 1,000 orders: 26 kB of posts per validator per batch and 27 rounds in the cheapest mode, 37.8 kB of checked preprocessing measured; 278 kB per order on chain, so 2.8 MB per validator per batch `[RAN via FR, FR-rs]`.

### 2.8 Sovereign cells

**What.** PT §4, unchanged: a cell is a hash chain of steps; its holder names witnesses (any authorities, including instances); witnesses keep 72–96 B per step and never see state; validity evidence is the receiver's choice among re-execution, witness re-execution, watchers, bisection and a recursive proof. A cell with more than one writer names one sequencer. Exchange between cells with different witnesses is §2.4's atomic step with the cells' witness sets in place of instances `[READ PT §0, §4]`.

**What v2 adds.** Any instance can serve as a witness and as an arbiter, and its certificates travel by §2.3. A cell's witness policy can name an instance and a few individuals together; uniqueness then holds for a receiver who trusts their intersection (PT §1.2's table) `[INFERRED]`.

**Built.** Nothing specific to cells beyond pqtr-sched's `Resolver` and seals. **Proved.** Nothing. **Open.** PT §9's list, with exit (who attests the step that leaves captured witnesses) and history rewriting by old witnesses first.

### 2.9 Membership

Each instance's descriptor carries its succession rule: an amendment by supermajority of the current roster (Constitutional Consensus), a parent that admits changes, or an issuer's signature. Install discipline applies (votes against a committed roster, a joiner counts only once it holds state, configuration identity in every signed message) `[READ via LIM §3]`. Whether to credit an instance is each relying party's choice. Nothing in the substrate counts identities. Open problem (b) asks what more can be had.

### 2.10 Anonymity

Near term `[INFERRED, following L24 §0.3 without its sampled tier]`:
- **Admission keys**: an account buys one-time hash verification keys in public; once per epoch the widest instance's validators shuffle all new keys of a class with a robust threshold computation off the hot path; a cell is admitted with a one-time signature under an unspent shuffled key. This removes the paying account from the envelope `[READ via L24 §0.3 item 1]`.
- **Batch venues** run every batch through the same threshold shuffle when minutes of latency are acceptable `[READ via L24 §0.3 item 3]`.
- **Uniform cells** and ticketed lanes, so a cell's size and slot say nothing.

The gap: no published shuffle is at once post-quantum, linear in M·L, constant-round, robust and secure against a third of 100 servers `[READ via L24 §0.4]`. Open problem (c).

---

## 3. Three transactions end to end

`[INFERRED]`

**A payment between two cells.** Alice's cell is witnessed by her policy (three friends and a 31-member instance); Bo accepts that policy. Alice takes one step naming Bo, gets a receipt (three attestations at 1.4 kB each plus the instance's list of 21 signatures, or a shared head certificate), and hands Bo the step and receipt. Bo re-executes the step. No arbiter, no release, no global anything.

**A swap across two instances.** X lives in instance I₁ (n = 31), Y in I₂ (n = 100). The parties found a lane at an arbiter R both accept (say I₂ itself, or a 100-member instance they both credit). Each instance orders a lock; R orders commit on the two receipts; each applies. Y's documents travel sealed to R's commit atom, so they open only on commit. If R's proposer aggregates the heads its block cites, R's validators check one proof per block (AG §5.4).

**A sealed-bid batch.** A venue instance V (30 operators) runs a freeze lane at a deadline. Bidders reserve tickets, seal to Γ = (t-of-V's tickets) AND (the pool atom of a 100-member instance P for the freeze height) to raise secrecy to both thresholds, and submit through a batch venue or an admission key. At the freeze V orders the included tickets; V releases the covers of exactly those; the function-release step opens p* and delivers fills; V's price certificate is a receipt any participant can check. A ticket left out stays sealed against every member of V and P.

---

## 4. Built, proved, open, cost: one table

| Piece | Built | Proved | Open | Cost (representative) |
|---|---|---|---|---|
| Instance core | minidregg Generic Simplex; pqtr-tske Tendermint harness | Simplex safety per committee (Lean); Tendermint agreement and locking (Isabelle) | liveness; crash-on-top statements; ratify forensics; durable votes | 186 kB per validator per block at n = 100; certificate 51–69 kB at n = 31 |
| Release after decision | pqtr-sched, pqtr-tske, pqtr-mpc | Theorem 7 end to end for Tendermint with the ROM; Theorem 8 for key generation | composition of 7 with 8; Simplex instantiation; concrete KEM | one share per member per slot; 4.6 kB signed release at n = 100, 144 B packed vote |
| Round-key layer | pqtr-tske, 13 tests | rule (b) at consensus level only | ROM lift; privacy of the hash-based sharing | 8.4 kB precommit and 3.3 MB of pads per 1,024 rounds at n = 100 |
| Composition by aggregates | Dovetail measured on our certificate shapes | Dovetail's soundness (ROM, Module-SIS) | hand-offs; merging cuts; a proof-system break | 107 kB per aggregate; cut of 100 × 31 in 0.96 s |
| Cross-instance atomic step | lane and joint-decision parts | on paper; small model | machine-checked proof; evidence across rosters | 2k + 1 receipts; 3–141 kB for the arbiter per transaction |
| Construction A policies | pqtr-sched, 26 tests | none | proof | 1,120 B per named member |
| Packed pool | pqtr-mpc packed, 68 tests | none | 2f secrecy; release liveness under f wrong votes; audit | 4.5 kB per validator per key at n = 100, 943 B at 2000; 1,088 B to seal |
| Tickets | pqtr-sched, EF prototype | none | anonymity layer around them | 192 B release per member for a prefix |
| Function release | Python and Rust simulators | none | preprocessing in the protocol; proof | 26 kB posts per validator per batch of 1,000 |
| Sovereign cells | `Resolver`, seals | none | exit, rewrite defence | 72–96 B per step per witness |
| Timed release | clock lanes in pqtr-sched | none | — | as the clock authority's atom |
| Anonymity | admission-key design (L24) | none | the shuffle (problem c) | minutes per epoch for the key shuffle |

---

## 5. Build and proof order

`[INFERRED]`
1. **State the instance's guarantees with crash faults on top**, in both proofs: n ≥ 3f + 2c + 1, q = n − f − c. It is the standing standard and neither proof says it.
2. **Instantiate PAPER's rule-(a) locale for Generic Simplex**, so the end-to-end release theorem covers the engine pqois will run, not only Tendermint.
3. **The ratify step and its forensic statement**, small enough to prove: any two certified conflicting histories convict q-intersection signers. It gives every instance a transferable, accountable certificate without touching the agreement path.
4. **Close the pool's two gaps**: release liveness under f wrong votes (anchors or a different decoder) and 2f secrecy (seed generation for silent-OLE, or batched bit-slot). Until then the pool is an atom to AND with, not a key to rely on.
5. **Cross-instance commit with an unsafe participant**: open problem (a)'s first experiment.
6. **The admission-key shuffle at the widest instance**: open problem (c)'s first experiment.
7. **Cells and venues on top**, as PT §8.2 orders them.

---

## 6. What v2 gives up, and what buying each back would cost

| Given up | Why | To buy back |
|---|---|---|
| One global state root | no global set | a cut over the instances a reader cares about; a lattice of cuts if all are safe (§2.3) |
| Global atomic composability | steps across instances pay a lane | put the parties in one instance; a k-party step costs one arbiter decision |
| Uniform security | each instance has its own f | the sender ANDs authorities; a receiver refuses objects whose witnesses it does not credit |
| One anonymity set | anonymity sets are per mint and per batch | mint admission keys at the widest instance |
| A light client that trusts nothing chosen | every certificate is an instance's | follow descriptors you chose; hold their keys (131–195 kB per 100 ML-DSA keys) |
| Probabilistic shortcuts | sampling is out | none wanted |

What v2 refuses outright: a sampled committee as an authority; a staked token; a mandatory validator set; a mandatory key.

---

## 7. Claims in this file that most need scrutiny

1. **"Scale by composition, never by sampling, meets every need sampling met."** It meets the needs of parties who can name an authority they trust. Two strangers with no common authority have no atomic step and no shared witness; sampling offered them one (the assembly nobody chose). v2's answer is the widest instance, which is a choice the strangers both make. Whether that re-centralizes is PT §9's worry, now sharper.
2. **"The arbiter sees only digests."** True of content; the lane, its participants' descriptors and timing are visible (PT §5.3).
3. **"A list below about n = 110, an aggregate above."** From byte counts with one-time signatures; with ML-DSA-65 lists the crossover is n ≈ 49 (AG §0 item 2).
4. **"The ratify step makes conflicting certified histories accountable for any number of faults."** Argued in AG §4, not proved, and it says nothing about uncertified disagreement on the MAC path.
5. **"The pool is the widest authority."** Its secrecy is f and its release needs 95 of 100 present under f wrong votes. A sender who reads "widest" as "strongest" is misled.

## Files

- `scripts/v2/instance_params.py`, `scripts/v2/instance_params.out`: the fault-budget table of §2.1.

## Superseded in part by core v3 (2026-12-21)

`core-v3.md` replaces the instance core of §2.1–2.2. Agreement is MAC-authenticated (Generic Simplex 1/3-VA or Forget-IT). Each validator signs one RATIFY message per height, and that message is the receipt, the accountability evidence, the carrier of its release share and the input to a Dovetail aggregate. Release follows a rule the sender chooses: a threshold k plus a timing, on ratify, after certificate, or after a horizon (core-v3 §3). The round-key layer of §2.2 leaves the core. Two caveats:
- No signature-free protocol is proved at n ≥ 3f + 2c + 1, so the core runs with c = 0 until open problem (d) is solved (core-v3 §2, `open-problems.md`).
- A fork of the MAC'd core above f convicts nobody (core-v3 §1.6).
