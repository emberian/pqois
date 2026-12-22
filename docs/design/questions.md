# pqois: open decisions for ember

2026-12-21. Written for a back-and-forth. Each question stands alone: the options, what each one commits us to, and what evidence would settle it. "Lean" is my current inclination with its reason; it is not a decision and should not prune anything. References: `limits.md` (§n), `variables.md` (R/K/X/H/O numbers), `architectures.md` (A, B, C).

The first six are roots: most other choices follow from them.

---

## Roots

### Q1. What must "scale-free" mean?  (R1)

The earlier lanes used a definition you never gave (every guarantee is against a constant fraction of everything), and it ruled out sampling. The negatives-revisited lane records your clarification as: deeply subquadratic total communication, sparse connectivity.

- (a) **Cost**: per-participant cost depends on its own activity, not on how many others exist.
- (b) **Grassroots**: groups can run alone and later coalesce; no global resource is mandatory.
- (c) **Churn**: joining or leaving touches few parties and triggers no global reconfiguration.
- (d) **Self-similar**: the same structure at every scale.
- (e) **Threshold**: constant fraction of everything, always.

*What would settle it.* Two concrete designs, and which one you would refuse: (i) an assembly of 100 drawn by lot guards a decision and fails with probability 2⁻³⁴ if 10% of the population is corrupt, 2⁻¹⁰ if 20% is; (ii) every validator must take part when anyone joins. Refusing (i) means (e). Refusing (ii) means some of (a)–(d).

*Lean*: (a)+(c) as requirements, (b) as the direction, (d) as a means, (e) only for named functions where you say so.

### Q2. What has to be global?  (R2)

- **A**: everything. One set orders, executes, stores, holds keys.
- **B**: a base that admits one outcome per lane, decides timeouts, publishes cuts, and releases on them. It never sees content. The parties to a decision make it. (Canton is a deployed system of this shape, with classical cryptography and no release layer.)
- **C**: nothing by necessity; bounded groups, federated recursively.

They nest (A's set can become B's base; B's base can become one of C's assemblies). The sub-question that cannot be deferred: **does the first validator set execute application logic and see content?** If yes, later scoping must take that away from it. If no, the first thing built is B's base.

*What would settle it.* For one concrete workload (Q7), write down the smallest thing a relying party needs from a global layer. If the answer is "that this decision is unique, and when it timed out", B's base suffices. If it is "that this call into someone else's contract ran atomically", it does not.

*Lean*: build the base of B first, at a size where it also works as a small A, with resolution lanes as its only interface.

### Q3. Which adversary?  (R3)

§1 of the ledger has one lower bound that decides the shape of everything: against an adversary that can corrupt a party *after* seeing that the party matters, no agreement is subquadratic. Every sparse or sampled design assumes that adversary away, by erasures and private selection, or by assuming corruption is slow or static.

- (a) Strongly adaptive, for everything → flat designs only.
- (b) Adaptive, but members can erase and can be selected privately → sampling is available for roles that speak once.
- (c) Static or slow relative to a term → standing sampled assemblies are available.
- (d) Different answers for safety, liveness and secrecy.
- And separately: is a briber who buys key material from otherwise-obedient members in scope (it sets secrecy thresholds), and is a future forger of today's signatures in scope (it decides whether forward-secure keys are mandatory)?

*What would settle it.* Who the operators are expected to be (Q4), and how long a term lasts compared with how fast you think an operator can be bought or coerced.

### Q4. Without $DREGG stake, what makes an identity scarce, and what can a judge take?  (R4, O2)

Families (the landscape lane's survey `../landscape/01-sybil-membership.md` covers the deployed examples): a named operator list amended by the incumbents; each user choosing its own notaries; vouching along a social graph; one person one seat; work or storage; a bond in another asset; a non-refundable admission fee plus service record.

Three things only you can answer:
1. Is a bond in **another asset** acceptable, or is the objection to staking as such?
2. Are fee flows that make operator income depend on $DREGG's value acceptable? Your own notes flag token-linked operator commissions as a legal fact pattern.
3. With nothing to slash, is "removal, loss of unvested income, reputation, and contract" enough of a deterrent for the roles in question, or do some roles need more?

*What would settle it.* A legal read on 1 and 2. For 3, list the roles (base validator, instance member, relay, key maker) and for each what the worst misbehaviour gains.

*Note.* By a 2026 result (§2), letting each party choose its own witnesses adds real tolerance for uniqueness and none for group consensus. So "users pick their notaries" is a full answer for single-owner objects and not for shared ones.

### Q5. How wide must atomic composability be?  (R6)

- (a) Any transaction may touch any state atomically (what smart-contract chains offer, and why everything conflicts with everything).
- (b) Atomic inside a group; across groups by an explicit joint decision that costs more the further apart they are.
- (c) Only asynchronous messages between scopes.

*What would settle it.* The first workload. A sealed-bid venue, a swap and a shared cell all fit (b). A lending market that liquidates against a global price feed in the same step may not.

### Q6. When a group is bad, who is allowed to be hurt?

A gives one threshold for everyone. B and C give a guarantee per group and bound the damage a bad group can do outward. For value, the bound is "what was placed in the group". For secrets there is no such bound: what a group saw, it saw.

- (a) Uniform security is required.
- (b) Scoped security is acceptable for value, with a conservation rule above each group.
- (c) Scoped security is acceptable for secrets too, provided the sender chooses the policy (group AND base, or several groups).

*What would settle it.* Your answer; then, for (c), the experiment in `architectures.md` §6 row 7 on one venue.

---

## Following from the roots

### Q7. What is the first workload?  (O7)

Candidates from the earlier work: a sealed-bid batch venue with a freeze round (L18's product-mix auction with positive dots and a certificate-checked price); atomic swaps; payments; energy dispatch as the long aim. The choice fixes Q5, most of Q8, and what the base must carry.

### Q8. Hiding: from whom, until when, at what threshold?  (H1, H3, H7)

- Until the decision and then public (plain release), or lasting (release to a recipient; branches that never open; only a function of the inputs released)?
- Threshold: the quorum of one set (2f+1 of n); or the deciding group AND a base quorum; or sender's choice per item.
- From the validators themselves: A cannot hide from them after release. B hides content from the base by never sending it.

*What would settle it.* The workload, plus one honest table: for each observer, what it learns before and after.

### Q9. Which release primitive is the main line?  (H2, H4)

Two couplings in `variables.md` change the earlier ranking:
1. Construction A's cost is a ciphertext linear in the group. At groups of 4–30 that is 4.5–34 kB with no key ceremony and a sender-chosen threshold.
2. Every jointly held key (threshold ML-KEM, TSKE, C1) must be reshared when its holders change.

So under B or C, construction A is the default and jointly held keys belong to slow-changing sets. Under A, the reverse can hold. C1 keeps its own job in every architecture: sealing to a label nobody registered, and to any future round from one key.

- Is C1 still "the actual interesting thing", and at which threshold: f+1 (v2, being built), 2f+1 (the v2-2f design), or the one-message variant the negatives lane reopened?
- Do we want dealer-sampled slot keys (about 30 kB independent of n, no MPC) explored as the compact option for large populations?

*What would settle it.* Q2. Then a ciphertext budget per workload.

### Q10. Ordering core: does the old disagreement still matter?  (K2, K3)

The prior-art lanes disagreed: uncertified DAG (one signature per block) versus slot-based signature-free Simplex (zero on the agreement path, and you hold a Lean safety proof for it). Under B the base carries tiny items and instances are small, so throughput under load stops being the deciding factor and the proof asset weighs more. Under A with heavy load the DAG argument returns.

- Single leader first, several proposers later? The Lean proof covers single-leader only.
- Is the 5f+1 fast variant of interest? Release pushes toward 3f+1, because the one-vote protocols force digest-bound shares.

*What would settle it.* A target item rate for the base and a target group size.

### Q11. Accountability: what is signed, what is the theorem, what is the remedy?  (K5, O1, O2, X9)

- With only COMMIT signed, two conflicting certificates in one view convict; a violation across views convicts nobody. Sign the fallback messages too, or accept the gap, or add a ratifier round?
- No forensic theorem exists for this protocol family. Is stating and proving one a goal?
- The minidregg ruling "no fsync anywhere" was made for a single-host demo. With one-time keys, a validator that forgets a vote both equivocates and exposes a forgeable leaf. Re-decide it for anything multi-host?
- Remedy without stake: see Q4.

### Q12. Timing assumptions.  (R5)

- Are synchronized clocks and slot deadlines acceptable? They buy inclusion guarantees, deadline-based hiding, and make timeouts cheap. They are an assumption partial synchrony does not make.
- Are synchrony windows acceptable for named sub-functions: fraud proofs, attributing silence, dispute periods?
- Is an asynchronous fallback wanted? The release layer can supply the coin it needs.

### Q13. What may an outsider's proof cost?  (O3)

One list of one-time signatures is 20 kB at 30 signers and 64 kB at 100; a chain of lists up a hierarchy is 60–320 kB; a hash-based aggregate is about 200 KiB at any size, with seconds of proving. No constant-size post-quantum certificate exists.

- Are tens to hundreds of kB per checkpoint acceptable for light clients and bridges?
- Is a recursive hash-based proof (one object for a whole history of hand-offs) a goal, or a later optimisation?

### Q14. Anonymity against scoping.  (H9, X8b)

Scoping shrinks who observes and also shrinks who you hide among.

- Should admission keys be minted by the widest layer available, so the anonymity set stays large even when decisions are local?
- Is a batch venue with tens of seconds of shuffle latency acceptable for the first workload? Nothing gives threshold-strength network anonymity at second-scale latency.
- Is privacy beyond one third wanted for submission (any-trust chains of 26–69 hops), accepting that a stall is possible and must be attributable?

### Q15. Fees: what are they for here?  (X8)

A fee prices resources, admits traffic, and allocates a contended global order. The third is a rent on a bottleneck that B and C largely remove.

- Is the aim "fees equal resource cost", with admission handled by keys bought in public?
- Is rate limiting along relationships (a party serves those it has a line with) worth exploring as an alternative to prices for admission? It is the grassroots answer and I did not examine it.
- Post-quantum signatures make bytes the dominant cost; is signature omission (hash-preimage votes, one signature per batch) a design principle?

### Q16. Governance and the emergency door.  (O8)

With no staked token, the validators decide, and the question is what binds them (the landscape lane's summary).

- A written amendment rule in the style of Constitutional Consensus, per group?
- A deliberately scoped fast path for replacing a broken cryptographic scheme, with its scope written down in advance?
- Under C-fed, is exit (leaving a group and re-homing) the main check, and are you content with that?

### Q17. What gets proved first?  (O6)

Candidates, in the order I would take them, each stated per committee so it is reusable in A, B and C:
1. The n−2f COMMIT lemma against the Lean engine as written.
2. The exposure-count invariant: release after the commit certificate keeps the number of exposed shares at most d, against an abstract quorum.
3. Admit-once and fail-at-deadline for the resolution-lane machine.
4. Liveness of the engine (proved for no roster size today).
5. A forensic theorem for whichever messages are signed.

Formal work for the release paper is in Isabelle/CryptHOL by your earlier decision; the consensus engine and its proofs are in Lean. Is the split "consensus in Lean, cryptographic games in Isabelle" intended to continue for pqois?

---

## Claims in this directory that most need your scrutiny

These are my inferences. Each carries weight in the comparison, and none has been checked by building anything.

1. **"B's base is exactly the resolution-lane machine."** If a workload needs more from the base than admit-once, timeout, cut and release, B grows back toward A.
2. **"Construction A gets better as groups shrink, and jointly held keys get worse as membership moves."** This reverses the ranking the release lanes worked under.
3. **"Recursion makes a global cut cost one bounded agreement per node per epoch."** True in the cost model; it assumes the tree of assemblies exists and survives churn, which the literature constructs once, for a static adversary.
4. **"Leaving is the remedy for capture."** It needs each member to hold its own certificates and a backup of its data outside the group. If that is impractical, C-fed has no answer for a member of a bad group.
5. **"Choosing your own witnesses helps uniqueness and not consensus."** I read the abstract and introduction of the 2026 paper, not its proofs.
6. **"A layer that never receives a value cannot leak it."** Obvious as stated; the question is how much the 72-byte item stream, its timing and its value flows give away.

## What I would ask first

Q2's sub-question (does the first set see content), Q3 (the adversary), and Q4 (what is scarce). With those three answered, most of `variables.md` collapses to a short list.

---

## Addendum from the participant-trust lane (2026-12-21): proposed changes

*Appended by the lane that wrote `participant-trust.md` ("PT" below). Nothing above this line was edited. These are proposals for the back-and-forth, in the same form as the questions above. ember's steer for that lane: "I'm hoping our own construction is flexible enough that it can scale from webs of trust to these other things, up to the participant really … i'm against totalizing architectures and towards flexibility, and i have in mind a mixed society of AIs and humans, with the legacy nations also still existing for a while at first".*

### Proposed changes to existing questions

**Q2 (what has to be global).** Add a fourth answer and consider making it the frame:
- **P**: what is common is a set of formats (authority descriptor, attestation, seal, lane, policy language, envelope, step record); every guarantee is a statement by an authority that some participant named. A is then one possible authority, B is the case where everyone names the same one, C-fed and C-mesh are ways authorities are formed (PT §7.1).
- The sub-question "does the first validator set see content?" becomes "does *any* authority see content by default?" PT's answer is no: witnesses and arbiters see digests; content goes to whoever the holder shows it to.
- *What would settle it*: PT §8.4's first experiment, running one lane resolution with the arbiter as a single key, a group of four, and a validator set, with no change on the parties' side.

**Q4 (what makes an identity scarce).** Option (g), "each user names its own notaries", moves from one option to the default, and the other options become choices each *pool or authority* makes for itself (committees.md §11 says the same: pools are plural). Two additions:
- Thresholds over keys mean nothing when one operator can run many agents. Policies need to count failure domains (PT §6.1). Who attests an authority's declared operator, jurisdiction or model family is open (PT §9 item 1).
- The note under Q4 stands and is now the organizing fact: chosen witnesses for uniqueness, one shared authority per joint decision.

**Q6 (who is allowed to be hurt).** Replace (b) with three cases (PT §5.2): issuer-witnessed assets need no containment; assets that circulate among strangers can name a home authority that keeps one balance per witness domain; unique objects (deeds, names) cannot be contained and need strong witnesses from genesis. (c) stands for secrets.

**Q7 (first workload).** Proposal: a two-party conditional sale with sealed delivery, one side a person with four chosen witnesses, the other an agent on a budget with a lease, through one lane at an arbiter both accept, with a three-step dispute path ending at a human arbitrator (PT §8.1). It is the two-party case of the L18 venue. An energy version replaces the file with a metered delivery and the custody receipt with a meter authority's attestation.

**Q9 (release primitive).** Sharpen coupling 1: construction A's ciphertext is linear in the number of authorities *named in the policy*, and a large quorum with a jointly held key counts as one. So "A for the policy, a joint key inside each large slow-moving authority" is one design, not two.

**Q11 (accountability).** Add the evidence table of PT §4.7. Two of its rows need no judge and no synchrony (double attestation by a witness or arbiter; double step by a holder). The custody row needs an attested absence at an authority both sides named in advance.

**Q14 (anonymity against scoping).** Add the unlinkable-witness setting (PT §4.2): a witness that logs 96 B of hashes per step and cannot link two steps of one cell. With a recursive prover this is Compact Shielded CSV's design; without one, a commit-then-reveal variant costs the same bytes and trusts the witness for the order of claims.

**Q15 (fees).** "Rate limiting along relationships" now has a concrete form to examine: a budget sub-cell, a per-era lease, and a hash-chain allowance of N calls handed from principal to agent (PT §6.1).

**Q17 (what gets proved first).** Add, after item 3 and stated against an abstract authority: swap atomicity relative to each party's own trust; containment (a faulty counterparty's witnesses cost you at most what you accepted from them); and that no evidence predicate fires on a party that followed its rule (PT §8.3).

### New questions

**Q18. Which kinds of validity evidence come first?**
A holder must convince a receiver that a step was valid. Options (PT §4.4): the receiver re-executes; the witnesses re-execute; watchers with a fraud window; a bisection dispute; a hash-based recursive proof (about 158 kB and about a second per step in the one measured post-quantum instance, on assumptions younger than the rest of the design).
*Lean*: receiver re-execution first, proofs only at a border where history must be hidden, and never as the only path.
*What would settle it*: a measured prover for one real cell program, and whether any first workload needs to hide an object's history from its receiver.

**Q19. May a cell wedge?**
With independent witnesses and no sequencer, a holder who sends two different steps can stick its own cell. Options: accept it as self-harm for single-writer cells; add an un-wedge clause at a named authority; require a sequencer for every cell. A cell with more than one writer needs a sequencer in every option (PT §4.3).

**Q20. How does a mixed society count independence?**
- Should descriptors carry declared operator, jurisdiction and model family, and who attests them?
- Is "at least one human" a constraint a policy may state, and what evidences it?
- What is ember's stance on agent keys: is an agent whose host can read its key a participant in its own right, or a capability of its host?

**Q21. How do legacy institutions attach, and what needs a legal read?**
Three forms (PT §6.2): evidence source for a lane; issuer of objects whose rules require its signature; last lane of a dispute path. Questions for a lawyer: enforceability of an award from a protocol-named arbiter; liability of a named witness or arbiter; whether operators of witnesses that see only hashes are service providers under the 2027 rules the landscape survey flags; whether having no single named validator set helps or hurts.

**Q22. Is an asset's home authority acceptable, or is it the totalizing structure returning?**
The home keeps one balance per witness domain so that a corrupt domain cannot export more than was deposited in it. It is chosen by the asset, sees only flows between domains, and is a centre for that asset. The alternative with no centre is issuer-witnessed money (personal and community credit, Shapiro's first tier). Which should the first workload's asset be?

**Q23. What must be true for exit to be real?**
A holder leaves its witnesses by a step the old witnesses attest, so dead or captured witnesses can freeze a cell. PT §4.8 proposes an exit clause fixed at genesis: a standing fallback authority may attest after an unanswered challenge. That widens the cell's trust statement to "the witnesses, or the fallback after a challenge". Is that acceptable as a default, and who is a reasonable default fallback when the holder names none?

### Proposed additions to `variables.md` (not made; that file was not edited)

| | Variable | Options |
|---|---|---|
| P1 | Witness policy of an object | self; t of m chosen; a group; a sampled assembly; a quorum; an institution; formulas over these |
| P2 | Witness-side item | authorized admit-once (72 B plus a holder signature); unlinkable log (96 B); commit-then-reveal |
| P3 | Validity evidence | the five rows of PT §4.4 |
| P4 | Arbiter of a cross-party step | a common acquaintance; the asset's home; a union group of both sides' witnesses; the widest quorum; none, with timelocks under synchrony |
| P5 | Delivery | disclose then lock; seal to the outcome with custody receipts |
| P6 | Containment of value | issuer-witnessed; home conservation rule; disclosure and discount |
| P7 | Delegation | budget sub-cell; lease length; capability format (MAC chain, signature chain, recursive credential, hash-chain allowance) |
| P8 | Independence in policies | keys; declared failure domains; who attests them |
| P9 | Exit | none; fallback authority after a challenge; parent in a federation |
| P10 | Rewrite defence | leaf erasure; anchoring in authorities the reader chooses; counterparties' logs; a pool's epoch union |

### Claims in `participant-trust.md` that most need scrutiny

Listed in its §9. The two I would look at first: that an authority's tag is a single-use seal, so witnessing and release are one interface; and that a cell with several writers needs exactly one sequencer.


---

## Update after `architecture-v2.md` (2026-12-21)

*Appended by the lane that wrote `architecture-v2.md`, `open-problems.md` and `retired-sampling.md`. Nothing above this line was edited.* ember's standing positions now fix several roots: the classical standard (f < n/3 Byzantine per agreeing set, crashes on top, every member counted, nothing sampled), no $DREGG staking, participant-chosen trust, scale by composition.

### Questions the standing positions answer

- **Q1.** The threshold reading holds per instance; scale comes from composing instances, so (a) and (c) hold for founding and leaving instances, not for joining a given one. Design (i), the assembly drawn by lot, is refused. Design (ii) is what joining an existing instance costs, and only that instance's members take part.
- **Q2.** Neither A nor B as such. v2 is the participant-trust frame (P) with classical instances as the authorities that agree; A is one large instance, B is everyone naming the same arbiter. Default answer to the sub-question: no authority sees content by default.
- **Q3.** Adaptive within f per instance. Nothing in v2 needs erasures or private selection for agreement, since nothing is sampled. The bribery question and the future-forger question stand (they set secrecy thresholds and forward security of hand-offs).
- **Q4.** No staking stands. The question moves to `open-problems.md` §B, which separates the impossible part (Douceur) from the per-instance and per-relying-party parts. The three questions for ember under Q4 (a bond in another asset; fee flows tied to $DREGG; whether removal and reputation deter) are still open and still need a legal read.
- **Q9.** Construction A is the policy layer; jointly held keys live inside large instances as pool atoms; C1 keeps its job for unregistered labels. Dealer-sampled slot keys are withdrawn.
- **Q10.** Simplex or Tendermint family. The release paper's end-to-end theorem is for a Tendermint model; the Lean safety proof is for Generic Simplex; joining them is v2 §5 item 2.
- **Q13.** A list for an instance below about 110 members (51–69 kB at 31), one Dovetail aggregate (106–117 kB) above, one aggregate per cut where many instances' heads travel together.
- **Q14.** Becomes `open-problems.md` §C. The sampled any-trust chains are withdrawn; admission keys minted by the widest instance stay the near-term answer.
- **Q17.** The order in v2 §5: crash-on-top statements in both proofs; the rule-(a) release locale for Generic Simplex; the ratify step's forensic statement; then cross-instance containment (`open-problems.md` §A.5).

### New questions

**Q24. Who sets the crash dial?** At n = 100 an instance can tolerate f = 33 Byzantine and no crash, or f = 20 Byzantine and 19 crashed, or points between (`architecture-v2.md` §2.1). Does each instance choose its point in its descriptor, or does pqois fix one for instances it recommends?

**Q25. Offer the chain-owned pool before its two gaps close?** Today a pool key opens for f + ℓ_s colluders (41 at n = 100) and release under f wrong votes needs 95 of 100 present (`architecture-v2.md` §2.5). Options: offer it now with that disclosure and only inside an AND; wait for 2f generation and anchored release; or build salted release anchors first.

**Q26. Arbiters in sequence.** An endorsement chain of m arbiters gives agreement if any one is safe and liveness only if all are live (`open-problems.md` §A.4 item 2). Is that a trade the protocol should offer to parties as an option in the founding record?

**Q27. Where may aggregates sit?** Inside an instance (aggregate quorum certificates on the agreement path) the instance's safety rests on Dovetail's soundness; at the joints only (ratify certificates, cuts, arbiter blocks) a break forges what outsiders see and frames members but does not split the members' own decisions (`aggregation.md` §4, §8). Joints only, or both?

**Q28. Two strangers with no authority in common.** Sampling offered them an assembly neither chose. v2 offers the widest instance, which both must choose to credit. Is that acceptable, or is it the totalizing structure returning by default (`architecture-v2.md` §7 claim 1)?
