# pqois design variables

2026-12-21. Every design piece as a variable with its options. Nothing here is fixed. Tags as in `limits.md` ("§" alone refers to `limits.md`).

How to read an entry:
- **Options** are listed without ranking unless a line says "evidence so far".
- **Depends on / constrains** names other variables by number.
- **Informed by** names the inputs that bear on the options.
- An option marked *(crude negative)* was tested once in a weak form and came back negative. Per ember's rule, that does not remove it; the pointer says what the stronger form is.
- An option marked *(excluded by ember)* is listed only so the exclusion is visible.

The variables fall in four layers. Root variables (R) are choices about what the system is for and whom it defends against; the others follow from them more than from each other.

| Layer | Variables |
|---|---|
| R. Roots | R1 what "scale-free" means; R2 what is global; R3 adversary; R4 Sybil resource; R5 timing model; R6 breadth of atomic composability |
| K. Agreement and membership | K1–K10 |
| X. State, data, execution, fees | X1–X9 |
| H. Hiding, release, anonymity, randomness | H1–H10 |
| O. Outsiders: accountability, light clients, bridges, assurance, governance | O1–O8 |

---

## R. Roots

### R1. What "scale-free" must mean
- **Options** (they can be combined):
  - (a) *Cost reading.* Total communication per decision is deeply subquadratic in the population, with sparse connectivity; per-participant cost depends on its own activity, not on N. The negatives-revisited lane records this as ember's clarification `[READ NR §4]`.
  - (b) *Grassroots reading.* Groups form and operate with no global resource and may later coalesce (Shapiro) `[READ via D1 §1]`.
  - (c) *Churn reading.* Joining or leaving touches O(polylog N) parties and no global reconfiguration.
  - (d) *Self-similar reading.* The same structure at every scale (recursive groups).
  - (e) *Threshold reading.* Every guarantee is against a constant fraction of everything. This was the root agent's definition, not ember's, and it rules out sampling `[READ TA I3]`.
- **Constrains**: R2, K1, K6, H4, O3. (e) forces a flat design; (a)–(d) admit sampling and scoping.
- **Informed by**: `limits.md` §1, §12; L14 with the audit's caveat; NR §4.

### R2. What is global
- **Options**: (a) everything: order, state, execution, data, membership, keys (one chain); (b) only uniqueness, cuts, absence decisions and last-resort keys (a notarizing base); (c) nothing by necessity: global facts are assembled on demand by recursion or sampling; (d) a mix chosen per application.
- **Depends on**: R1, R6. **Constrains**: almost everything below.
- **Informed by**: the table "what must be global" in §2; TA synthesis S7.

### R3. Adversary
- **Options**, per property (safety, liveness, secrecy may differ):
  - corrupt fraction: under 1/3 of a set; 20% + 20% crashed (Alpenglow's); under 1/2 with synchrony; per-user chosen trust.
  - adaptivity: static; adaptive with erasures and secret self-selection; strongly adaptive (after-the-fact removal).
  - rationality: Byzantine only; plus a briber who buys key material from members who otherwise follow the protocol (L12's "Col(c)") `[READ pqtr docs/c1/v2-2f/design.md §1]`.
  - quantum: harvest-now-decrypt-later only; or signatures also assumed forgeable by a future adversary (long-range).
- **Constrains**: K1 (sampling needs "not strongly adaptive"), H4, H5, O1.
- **Informed by**: §1 (the strongly adaptive lower bound), §7, §9; NR §4 "what survives which adversary".

### R4. Sybil resource (who may be a validator, witness or group member)
- **Options**:
  - (a) stake in $DREGG *(excluded by ember)*;
  - (b) a bond in another asset, held on this chain or elsewhere;
  - (c) an allowlist of known operators, changed by an amendment rule;
  - (d) vouching along a social graph (breadstuffs' gate admitted "genesis seed, or vouched by N members, or bonded" `[READ via prior-art report §3.3]`; the grassroots line assumes "mutually-known identities");
  - (e) a non-refundable admission fee plus accumulated service record;
  - (f) proof of a physical resource (storage or bandwidth actually served);
  - (g) no global answer: each user or group names its own notaries (CryptoConcurrency; Stellar-style). By the result in §2 this helps for uniqueness and not for group consensus.
- **Constrains**: K6, K7, O2 (what a judge can take), X8, O8.
- **Informed by**: §3; ember's stance notes (legal exposure of token-staked operators); the landscape lane's survey of membership without a staked token, which sorts deployed systems into named sets, per-node trust choices, personhood, work or storage, vouching, constitutional amendment, and security borrowed in another asset, and concludes that sortition, subsampling, trusted hardware and reputation "are layers, not bases" `[READ ../landscape/01-sybil-membership.md §0 only]`.
- **Note**: any option in which operator income accrues to $DREGG holders should be flagged for ember separately from staking.

### R5. Timing model
- **Options**: (a) partial synchrony only; (b) plus synchronized clocks and slot deadlines (Cadence, Alpenglow, Anza MCP); (c) plus an asynchronous fallback driven by a coin; (d) synchrony for a named sub-function only (challenge windows, attribution of silence, timelocks).
- **Constrains**: K2, K3, H6, O1. Deadline-based hiding and inclusion need (b); fraud proofs and liveness attribution need (d).
- **Informed by**: §1, §2 (absence decisions), §9.

### R6. Breadth of atomic composability
- **Options**: (a) global: any transaction may touch any state atomically; (b) within a group, and across groups by an explicit joint decision; (c) asynchronous messages only between scopes.
- **Depends on**: R2. **Constrains**: X1, X2, K8.
- **Informed by**: §2 (consensus number k; atomic commit); Sui's removal of its fast path `[READ via D2 §2.4]`; minidregg's joint decisions.

---

## K. Agreement and membership

### K1. Shape of the agreeing set
- **Options**: (a) one flat set; (b) one flat base plus many small instances; (c) recursive groups (a tree or DAG of bounded-size assemblies); (d) per-object sampled witness sets; (e) committees sampled per task.
- **Sizes for sampled sets** `[RAN §1]`: one honest member suffices: 26 at one third corrupt; honest majority: 416 at one third; under one third corrupt in the sample: 120 at 10%, 504 at 20%, 1,426 at 25%, impossible at one third.
- **Depends on**: R1, R2, R3. **Constrains**: K2, K5, O3, H3.
- **Informed by**: §1, §3, §4; the landscape lane's file on scalable consensus (lower bounds, the almost-everywhere line, succinct certificates, sortition, sampling) `[READ ../landscape/02-consensus-scalable.md §0, §2–4]`; NR §4 (three jobs of sampling) *(crude negative: L14's rejection of sampling tested only honest-majority computing committees under definition R1(e); NR §4 calls it an artifact)*.

### K2. Ordering core (wherever a total order is used)
- **Options**: (a) Generic Simplex with 1/3-VA, signature-free agreement path (minidregg has a Lean safety proof for n ≥ 3f+1 `[READ via prior-art report §0]`); (b) its Fast VA at n ≥ 5f+1; (c) Simple-IT; (d) a per-slot proposal vector (Quantum Chorus/Coda); (e) an uncertified DAG (Cordial Miners, Constitutional Consensus, Mysticeti), with the published liveness gaps and pacemaker repairs noted in D1 §0; (f) Alpenglow/Quantumglow; (g) no ordering core: lattice agreement on cuts plus per-object broadcast.
- **Depends on**: R5, K1, K4. **Constrains**: H6 (where a share can ride), O1, O3.
- **Informed by**: E §1–4; D1; the unresolved disagreement between D1 and E recorded in the prior-art report §5.1.

### K3. Proposers
- **Options**: (a) one leader per view; (b) several proposers per slot with a merge rule; (c) every member every round (DAG); (d) leaderless with hindsight ranking by a beacon (ML-FVS, blog post only `[READ via E §4.3]`).
- **Depends on**: K2, R5. **Constrains**: H1 (proposer sealing), X8.
- **Informed by**: E §4.1; no published protocol combines post-quantum consensus, several proposers and proposals sealed until consensus `[READ E §0]`.

### K4. Vote authentication
- **Options**: (a) MACs only; (b) one-time hash signatures (952 B, 24 B registered key) on chosen messages; (c) ML-DSA; (d) hybrid classical + post-quantum; (e) the vote is a pre-registered hash preimage (24–32 B) where the message has no free content.
- **Constrains**: O1, O3, K9, X9.
- **Informed by**: F §1.3, §5, §6; E §3.2; TA synthesis S8.

### K5. Which messages are signed (transferable)
- **Options**: (a) the proposer's header and COMMIT only; (b) plus the fallback messages (candidate ⊥, ready), so that cross-view violations leave evidence; (c) everything; (d) a ratifier round whose only purpose is to make disagreement require one double signature.
- **Depends on**: K2, K4. **Constrains**: O1.
- **Informed by**: §9; E §3.2 item 3.

### K6. Membership change protocol
- **Options**: (a) static; (b) epoch boundary decided by the ordering core, with install discipline D0–D8; (c) Constitutional Consensus amendment and coronate hand-off; (d) lattice agreement over configurations with forward-secure keys (Pastro); (e) per-group amendment, notarized by a base; (f) federation: join by mutual consent, leave unilaterally, assemblies re-drawn by sortition.
- **Depends on**: R4, K1. **Constrains**: H3 (key resharing), O3 (hand-off certificates), K9.
- **Informed by**: §3; prior-art report §3.3, §5.6.

### K7. Leaving
- **Options**: (a) announced, with a drain period and an obligation to release owed secrets (L13: "a bond held until its last lane resolves"); (b) silent leaving tolerated in a layer that gives up finality or accountability; (c) silent leaving tolerated because the leaver's duties are covered by a backup quorum (NR §8.3's makers are not needed at release).
- **Depends on**: R3, R4. **Constrains**: H3, H6.
- **Informed by**: §3 (the two dynamic-availability impossibilities).

### K8. Cross-scope atomic decisions
- **Options**: (a) not needed (one scope); (b) all-yes among the participants' groups with the last voter holding the abort (minidregg `JointDecisionRecovery`); (c) a shared certifying log decides commit or abort; (d) timelocks under synchrony; (e) escalation to the lowest common ancestor in a hierarchy.
- **Depends on**: R6, K1, R5.
- **Informed by**: §2 (atomic commit row).

### K9. Key lifecycle for signers
- **Options**: (a) long-lived keys; (b) per-epoch Merkle tree of one-time keys, root registered on chain; (c) the same tree also carries release seeds and is ratcheted and erased, giving forward security (TA synthesis S8); (d) leaf index derived from (slot, message type) as in Ethereum's draft.
- **Constrains**: X9 (the durable vote log is mandatory with one-time keys), O3.
- **Informed by**: F §6.

### K10. Soft global state
- **Options**: for things where convergence with high probability is enough (peer lists, clock offsets, fee levels, population estimates): (a) decided by the ordering core like everything else; (b) gossip and sampled voting; (c) not maintained.
- **Informed by**: §12.

---

## X. State, data, execution, fees

### X1. Data model
- **Options**: (a) accounts with global cells; (b) objects or cells with declared read and write footprints and per-object versions (minidregg `World.admit` shape); (c) owned/shared typing; (d) single-use seals with state held by owners (client-side validation).
- **Constrains**: X2, X4. A fee well or system cell written by every transaction makes every transaction conflict (§5).
- **Informed by**: prior-art report §3.4–3.5; D2 §1.

### X2. Path for single-writer operations
- **Options**: (a) ordered like everything else; (b) a consensus-free certificate path *(crude negative: breadstuffs' fast path never certified a turn; Sui removed its own; per-transfer post-quantum certificates are 64–222 kB. The stronger forms are: votes batched under one signature per validator per tick; or notarization of a 72-byte commitment instead of the transaction)*; (c) per-object witnesses chosen by the owner.
- **Depends on**: X1, K4, H1 (sealed items gain nothing from (b), §7).
- **Informed by**: D2 §2–5.

### X3. Execution timing
- **Options**: (a) order then execute, with a stated state-root lag; (b) execute then order; (c) execution by the parties, only commitments ordered.
- **Constrains**: X8 (fee solvency rule), O3.
- **Informed by**: §5; D2 §6.

### X4. Who verifies execution
- **Options**: (a) every validator re-executes; (b) a sampled any-trust set re-executes, with fraud proofs; (c) a validity proof; (d) the parties that rely on the result; (e) by tier: (d) inside a group, (b) or (c) for outsiders.
- **Depends on**: R3, R5 (fraud proofs need a window). **Constrains**: X5, O3.
- **Informed by**: §5.

### X5. Data availability
- **Options**: (a) every validator stores everything; (b) coded dispersal among validators; (c) sampling by light clients (hash-based, with fraud proofs or a proximity test); (d) the participants hold their own data plus an any-trust backup; (e) the owner holds it.
- **Depends on**: X4, K1.
- **Informed by**: §4.

### X6. State commitment
- **Options**: (a) one root per block over a total order; (b) one root per cut, with no order inside the cut; (c) per-object heads with certificates, and a cut only for freshness; (d) recursive proof per object.
- **Depends on**: R2. **Constrains**: O3.
- **Informed by**: §2 (cuts), §10.

### X7. History and provenance for a receiver
- **Options**: (a) the chain validated it (nothing to carry); (b) the receiver gets the object's history; (c) a recursive proof of the history; (d) periodic settlement into base-validated balances.
- **Depends on**: X4, X6. Only arises when R2 ≠ (a).

### X8. Fees
Four sub-variables; the first three follow the three jobs in §6:
- **X8a. What is charged**: bytes; computation; state growth; release shares (one per lane resolved, L13 §2.6); notarizations; anonymity work (L24: every anonymous action that costs validators work shows a key first).
- **X8b. Envelope**: (a) clear payer and fee; (b) admission keys (L24 §5.2); (c) membership proof (twenty times the cell at 1.5 kB cells `[READ L24 §5.2]`); (d) relationship credit: a server serves those it has a line with.
- **X8c. Allocation under contention**: (a) base fee with burn; (b) priority by number of keys attached (a visible bid, L24 §5.5); (c) per-scope pricing so there is no global auction; (d) multi-proposer mechanisms.
- **X8d. Byte dimension**: post-quantum signatures make bytes the dominant cost (an ML-DSA-44 signature plus key is 3,732 B against 65 B for ECDSA), so a fee design needs a byte price, aggregation, or signature omission `[READ ../landscape/06-fees-mev-ordering.md §0 only]`.
- **Depends on**: X3 (solvency), H1, R4.
- **Informed by**: §6; D2 §6; L24 §5.

### X9. Durability
- **Options**: (a) votes and release records written and synced before sending; (b) no sync (minidregg's demo ruling); (c) deterministic signing so that re-signing the same message is harmless, plus a record to refuse a different one.
- **Depends on**: K4, K9. With one-time keys, (b) turns a crash into a forgeable leaf and evidence against an honest node (§9).

---

## H. Hiding, release, anonymity, randomness

### H1. Sealing rule (L16 §0.1)
- **Options**: (1) name the slot; (2) name yourself (ticketed or reserved lanes; a per-ciphertext identity); (3) name nothing, the key is a function of the chosen batch; (4) share the payload itself, no key; (5) seal to yourself and open later (commit–reveal, with its free option). Per party: proposer-sealed proposals and user-sealed transactions are different cases.
- **Depends on**: K3, R5. **Constrains**: H2, H7.
- **Informed by**: L16 §0–0.1, §22; TA synthesis S9 (each construction has a different job).

### H2. Release primitive, per job
- **Options**:
  - construction A, per-operator committed schedules (pqtr-sched): no ceremony, sender picks policy and threshold, ciphertext n·1,136 B per leaf, 64 B release;
  - exact threshold ML-KEM by MPC (pqtr-mpc): 1.1 kB ciphertext, 38.5 kB per validator per key to generate, privacy f as built;
  - TSKE linear dealing (pqtr-tske): 2.8 kB ciphertext, 2.6 kB release, privacy 2f when every validator deals;
  - C1 threshold IBE for arbitrary identities: v2 at t = f+1; a 2f+1 design (`v2-2f`); a one-message variant by nonce matrix (NR §8.1, unchecked);
  - hash-only secret sharing dealt by the sealer (ASKS in minidregg's private backend; Anza's packed sharing): no keys, proposer-side only;
  - dealer-sampled slot keys (NR §8.3): k stock encapsulations to keys made by sampled makers and backed up at a quorum, about 30 kB independent of n, verifiable dealing open;
  - hybrid: one threshold-ML-KEM outer layer over a compact inner layer (NR §2).
- **Depends on**: H1, K1 (group size decides whether A's linear ciphertext is large), K6 (churn decides whether a jointly held key is affordable).
- **Informed by**: L13 §1.2; pqtr reports; NR §2, §8; TA syntheses S9, S10.

### H3. Secrecy threshold and where it is set
- **Options**: f+1; honest majority; 2f+1 (the consensus quorum); sender's choice (construction A); any-trust over a sample for generation with a full-population threshold for storage (NR §8.3, §9).
- **The three places it is set** (L12 §0): generation, storage, and the moment of release.
- **Depends on**: R3, H2. **Constrains**: packing (none at full quorum, §7).
- **Informed by**: L12; L19 §6; NR §9.

### H4. Generation of jointly held keys
- **Options**: (a) all validators, packed, information-theoretic (L14 design A); (b) honest majority with abort (L12 G1); (c) 2f-private with computational multiplication (L12 G2; additive committee with silent pairwise correlations, NR §5); (d) sparse one-shot dealing by about 400 self-selected dealers (NR §8.2); (e) none: only locally generated keys.
- **Depends on**: H3, R3, K1.
- **Informed by**: L12 §4; L14 *(crude negative on (d)-like designs, see K1)*; NR §4–5, §8.2.

### H5. Bribery posture
- **Options**: (a) accept, and calibrate the threshold; (b) make use surface (consumers verify releases on chain) so that evidence bites; (c) cap value per key and shorten windows by erasure; (d) snitch rewards; (e) never sample small or hidden rosters (L19 §6) versus hidden rosters as a soft option (L17). The audit records that L17 and L19 disagree on (e) `[READ TA K1]`; NR §7 narrows it: a real bound for the black-box family against bribery, an artifact against static corruption.
- **Depends on**: R3, R4 (what can be taken from a seller).

### H6. Release timing and binding
- **Options**: (a) after local decision only; (b) on the locked vote, bound to (view) or (view, digest), threshold equal to the quorum, with (a) as the slow path; (c) at a deadline, outcome-independent (Cadence's choice: "too late to react"); (d) two-layer: an outcome-independent round key at the quorum wrapping the outcome share.
- **Depends on**: K2 (E §4.3 gives the row per protocol), H3.
- **Informed by**: L19 §2.1; E §4.3; the unproved n−2f COMMIT lemma.

### H7. What a release may reveal
- **Options** (L13): the key to everyone; to a recipient only; one branch of several with the others erased; a linear function of the sealed inputs; a checked result (a clearing price with a certificate, L18 design d).
- **Constraint**: sum-only release is safe in one dimension and a full disclosure in two or more (§7).
- **Informed by**: L13 §2; L18.

### H8. Evidence kinds a release may be conditioned on
- **Options**: own-ledger state; clock; another chain's light-client state; signed packets from a named set; TLS-notarized receipts (ember: bilateral use only, not public evidence).
- **Wiring**: admit-then-release through a chain, or direct release by the source as its own authority.
- **Informed by**: L13 §2.6.

### H9. Anonymity of submission, payment and reads
- **Options**: tiers from L24 §5: direct; relay chain of h validators (weak against deviating relays, ticketed lanes only); batch venue by threshold shuffle (tens of seconds); any-trust chain of 26–69 hops (NR §8.4). Reads: ramp-coded Shamir PIR over validators; lattice single-server PIR; two-server DPF. Payment: admission keys or membership proofs.
- **Depends on**: X8b, H1, K1 (a small group changes who the observers are).
- **Informed by**: L24; NR §1 *(crude negative: the DPF mempool cost figure was an artifact as a cost objection; the trust model was the real problem)*.

### H10. Randomness
- **Options**: (a) none in consensus (round-robin); (b) beacon from released jointly held keys; (c) hash-only shared-secret beacon (ASKS plus agreement on a dealer set, lane C's composition); (d) per-validator committed seeds combined with a later beacon value, as private lottery tickets (§11); (e) a coin for an asynchronous fallback.
- **Depends on**: H2, H4. **Constrains**: K1 (sampling needs it), K3(d).
- **Informed by**: §11; prior-art report §5.8.

---

## O. Outsiders

### O1. Accountability target
- **Options**: (a) none; (b) equivocation by a named key at one well-defined step; (c) full forensic support for safety violations up to 2f faults, with a stated theorem; (d) release misbehaviour: losing-outcome release and early release (L19 §6); (e) liveness faults, under synchrony.
- **Depends on**: K4, K5, R5.
- **Informed by**: §9.

### O2. Judge and remedy
- **Options**: judge: (a) the chain itself; (b) a parent or base layer; (c) any third party holding the evidence. Remedy: exclusion; forfeiture of unvested income; a bond in another asset; whistleblower payment; legal recourse against known operators.
- **Depends on**: R4.
- **Informed by**: §9; breadstuffs' "bond as a cell, slash as a move" and its custody-receipt fraud proofs where "the adjudicator reads the owner's cell and not the disputant" `[READ via prior-art report §3.5, §3.11]`.

### O3. Finality proof for outsiders
- **Options**: (a) list of signatures per checkpoint; (b) hash-based SNARK aggregate per checkpoint; (c) chain of small lists up a hierarchy; (d) one recursive proof; (e) none (participants only).
- **Depends on**: K1, K4, K6, X6.
- **Informed by**: §10.

### O4. Bridges and inbound evidence
- **Options**: per evidence kind in H8; outbound proofs must stay post-quantum to the last step (breadstuffs' Groth16 wrap does not).
- **Informed by**: prior-art report §3.10; L15 (swaps), not read in this lane.

### O5. Network overlay
- **Options**: (a) full mesh among validators; (b) gossip with peer scoring (breadstuffs `net/` structure, classical cryptography to replace); (c) bounded-degree overlay with sampled long links; (d) relays for dissemination (Rotor-style).
- **Depends on**: K1. **Constrains**: H9, §3's isolation risk.

### O6. Formal assurance targets
- **Options** (not exclusive): the n−2f COMMIT lemma; the exposure-count invariant (TA synthesis S3: "release after the commit certificate keeps the exposure count at most d", against an abstract quorum); liveness of the Simplex engine; the forensic theorem; the fee-solvency invariant; the joint-decision commit/abort theorems already in minidregg; the EPE secrecy game.
- **Note** `[INFERRED]`: minidregg's safety theorems are stated for every committee with n ≥ 3f+1. A proof per committee is reusable wherever agreement is scoped: once in a flat chain, per instance and for the base in a notarized design, at every node of a hierarchy.

### O7. Markets and clearing (the first workload)
- **Options**: sealed-bid batch with a freeze round; product-mix auction with positive dots and a certificate-checked price (L18 recommendation); linear release for one-dimensional aggregates only.
- **Depends on**: H7, R6 (a venue is naturally a scope).
- **Informed by**: L18; ember's dark-coordination paper (not opened in this lane).

### O8. Governance and upgrades
- **Options**: (a) the validators decide, bound by a written amendment rule (Constitutional Consensus: one member one vote, self-referential amendment); (b) a second chamber with a different electorate; (c) sortition juries; (d) versioned, opt-in rules so that old state is never rewritten; (e) a deliberately scoped fast door for replacing a broken cryptographic scheme; (f) per group, with exit as the check (C-fed).
- **Depends on**: R4, K1, K6.
- **Informed by**: the landscape lane: with no staked token "the default answer is 'the validators decide', and the design question is what binds them"; every surveyed system has a faster side door for security fixes controlled by a small named group; a named set that votes on interventions is an identifiable group legally `[READ ../landscape/09-governance-upgrades.md §0 only]`.

---

## Dependencies worth seeing at once

```
R1 scale-free ──► R2 what is global ──► K1 shape of agreeing set ──► K2 core, K6 membership, O3 proofs
                         │                      │
R3 adversary ────────────┼──► sampling allowed? ┘
R4 Sybil resource ───────┼──► K6, K7, O2 remedy, X8
R5 timing ───────────────┼──► K2, H6, fraud-proof windows (X4), liveness blame (O1)
R6 composability ────────┘──► X1 data model, K8 cross-scope decisions

K1 group size ──► H2 release primitive (small groups: construction A is small and needs no ceremony)
K6 churn ───────► H2/H4 (jointly held keys must be reshared on every change)
K2 core ────────► H6 where a share rides; K5 what is signed; O1 what a judge can prove
K4 vote format ─► K9 key trees ─► X9 durable log; O3 certificate size
H1 sealing rule ► X2 (sealed items gain nothing from a consensus-free path); X8b envelope
```

Three couplings that surprised me `[INFERRED]`:
1. **Group size and release primitive.** Construction A's one real cost is a ciphertext linear in the group. At a group of 4–30 it is 4.5–34 kB `[RAN §2]`, with no key ceremony and a sender-chosen threshold. Scoped agreement makes the simplest release primitive the best one.
2. **Churn and jointly held keys.** Every jointly held key (threshold ML-KEM, TSKE, C1) must be reshared when its holders change. Flexible joining and leaving therefore pushes toward keys that are local to one operator, or toward keys whose holders are a slow-changing base.
3. **Vote keys, release seeds and forward security are one object.** A per-epoch committed tree of one-time secrets serves all three, and its erasure is what makes "left the set" mean "can no longer sign for it" (K9(c)).
