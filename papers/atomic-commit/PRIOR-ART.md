# Prior art for "Who Must Be Safe for an Atomic Step?"

Literature search, 22 December 2026. A working note beside the paper; nothing in `main.tex` or `rewrite/` was changed.
It answers the four questions that `rewrite/NOTES.md` §2 item 3 leaves open ("a search is owed before deposit").

**How to read the tags.** Every work below was opened for this note. [ABS] abstract and introduction; [PART §] the named
part; [GREP] full text searched for the named terms and the hits read in context. Quotations are from the text I opened.
Venues are given only where the text or the index row I saw shows them. "paperbin" is the local paper library, "mirror" the local IACR ePrint mirror; sixteen fetched papers were added to
paperbin under `YEAR-authors-title-arxivid` names.

**What the search consisted of, and what it did not.**
- Done: the mirror's title index (28,284 live records, through 2026/3434) for commit, cross-chain, cross-shard, light client,
  accountable, forensic, reconfiguration, long-range, checkpoint, sidechain, sharding, arbiters; paperbin by file name;
  lexical search over arXiv titles and abstracts and over OpenAlex titles (Scry); seven web searches; two specifications
  read at source (IBC ICS-07, Ethereum Altair light-client sync protocol) and one CometBFT specification page.
- **Not done:** semantic (embedding) search, which the key in use does not allow; Kagi (rate-limited); Semantic Scholar
  (server down). Forward-citation lists of Lamport 2002, Tas–Tse–Wang, IA-CCF and Byzcuit were **not** walked. The arXiv
  lexical index returned few rows for three- and four-word queries, so an empty result there means little. Conference
  proceedings without arXiv or ePrint copies (VLDB, SIGMOD, SRDS sharding and commit papers such as AHL, ByShard, SharPer,
  RingBFT) were not opened. Nobody in the field was asked.

---

## (a) The trade-off l > m/2, s ≥ 2(m − l) + 1 for commit, and its attainment

### Closest works

1. **L. Lamport, "Lower Bounds for Asynchronous Consensus", note of 2002 and MSR-TR-2004-72 (2006).** In paperbin.
   Re-read by the rewrite lane, not by me. The inequality N > 2F + M for consensus; the paper cites it.

2. **E. N. Tas, D. Tse, Y. Wang, "A Circuit Approach to Constructing Blockchains on Blockchains", arXiv 2402.00220.** [PART §1.2–1.4, §2] In paperbin. Theorem 1: "Consider the partially synchronous setting. For any integers
   k ≥ 1, l and s such that ⌊k/2⌋ + 1 ≤ l ≤ k and s ≥ 2(k − l) + 1, the tuple (k, s, l) is achievable", where achievable
   means an overlay blockchain that is safe if s or more underlay chains are safe and live if l or more are live.
   Theorem 2: for s < 2(k − l) + 1, and for every l ≤ k/2, "no protocol can satisfy" both, even when safety may assume
   that all underlay chains are live and liveness that all are safe. Its text states the reason in the paper's own terms:
   "any two quorums of underlay chains required for the liveness of the overlay blockchain must intersect at an underlay
   chain whose safety is required for the overlay's safety." The components are whole chains that can each be unsafe or
   dead, as the arbiters are here. The task is a ledger, not a commit. It does not mention atomic commit, swaps or
   two-phase commit [GREP atomic, commit protocol, two-phase, swap].

3. **E. N. Tas, R. Han, D. Tse, F. Yu, K. Nazirkhanova, "Interchain Timestamping for Mesh Security", arXiv 2305.07830.** [ABS; GREP atomic, commit] A consumer chain timestamps to k provider chains in sequence. As Tas–Tse–Wang
   summarize it, "safety of the overlay blockchain requires only one of the underlay blockchains to be safe, while liveness
   of the overlay blockchain requires all of the underlay blockchains to be live." This is the point (m, 1, m), the
   paper's chain, for a ledger. No commit.

4. **I. Sheff, X. Wang, R. van Renesse, A. C. Myers, "Heterogeneous Paxos: Technical Report", arXiv 2011.08253v2.** [ABS; PART §3.7–3.8, §5.3, §9.1] Consensus in which each learner has its own quorums and each pair of learners
   its own safe sets. Definition 16: a learner graph is valid iff for learners a and b that must agree "all of their
   quorums feature at least one safe acceptor in their intersection". §3.8 derives from the quorums a "(necessary) bound on
   the safe sets". §9.1 "Cross-Domain Commits" applies it to atomic commit on two chains: "each quorum necessary for a
   dual-data-structure protocol is the union of one quorum from each component type." The acceptors are single machines
   of the two chains taking part in one consensus instance, not instances that certify as wholes, and there is no
   counting statement and no lower-bound proof for commit.

5. **I. Sheff, X. Wang, H. Ni, R. van Renesse, A. C. Myers, "Charlotte: Composable Authenticated Distributed Data
   Structures, Technical Report", arXiv 1905.03888.** [ABS; PART §6.3] §6.3.2: to commit one block atomically to two
   chains one needs "a single integrity attestation which represents a commitment to all of them", whose quorum "is the
   union of one quorum from each component type". This is the row "all participants" of the paper's table of arbiter choices (never
   disagree, block if any participant is dead), with the validators of both chains voting in one instance.

6. **A. Küpçü, A. Lysyanskaya, "Optimistic Fair Exchange with Multiple Arbiters", ePrint 2009/069 (published version: doi 10.1007/978-3-642-15497-3_30, 2010).**
   [ABS; PART Lemma 6 and its discussion] In the mirror. Fair exchange with several arbiters that "do not communicate with
   each other, but only to Alice and Bob" (DAFE protocols): "We prove that no DAFE protocol can meaningfully exist", and
   for protocols with timeouts no bound on the number of honest arbiters better than Avoine and Vaudenay's is possible.
   This is the published form of the paper's observation that "a threshold of independent deciders is not a consensus
   among them" (runs I1 to I3). Its arbiters are single trusted parties contacted only on dispute, and the result is for
   autonomous arbiters; the paper's later arbiters see the earlier ones' certificates, which is why its chain is not
   excluded. OpenAlex also lists a 2013 brief announcement by the same authors, "Impossibility Results for Optimistic
   Fair Exchange with Multiple Autonomous Arbiters", which I did not open.

7. **R. van Glabbeek, V. Gramoli, P. Tholoniat, "Cross-Chain Payment Protocols with Success Guarantees", arXiv
   1912.04513.** [ABS; PART Theorem 1, Theorem 2, the transaction-manager implementation] Theorem 1: "If communications
   are partially synchronous (assuming that customers may crash), then there is no eventually terminating cross-chain
   payment protocol with strong liveness guarantees." A weaker liveness is attained with a transaction manager, which they
   implement by validators with certificates of f + 1 signatures. Escrows are trusted. It bears on the paper's
   non-triviality (the weak form) and on "a lock has no timer", not on the trade-off.

8. **Consensus-only refinements of the same inequality**, none of which mentions commit [GREP atomic, commit protocol,
   two-phase]: J. Neu, S. Sridhar, L. Yang, D. Tse, "Optimal Flexible Consensus and its Application to Ethereum", ePrint
   2023/1211 [ABS; hits] ("the classic impossibility result 2t^L + t^S ≤ 1" per client); A. Momose, L. Ren,
   "Multi-Threshold Byzantine Fault Tolerance", ePrint 2021/671 [ABS; hits] (four thresholds, tight bounds for SMR).
   UpRight and Flexible BFT are in paperbin and already cited.

9. **Cross-chain commit protocols that assume every chain safe** [ABS; GREP byzantine, trusted, impossib, lower bound]:
   Y. Xue, D. Jin, M. Herlihy, "Fault-tolerant and Expressive Cross-Chain Swaps", arXiv 2211.00208 ("We rule out attacks
   on blockchain itself"); D. Engel, M. Herlihy, Y. Xue, "Failure is (literally) an Option: Atomic Commitment vs
   Optionality in Decentralized Finance", arXiv 2109.12167 (tutorial); H. Lu, A. Jajoo, K. S. Namjoshi, "Atomicity and
   Abstraction for Cross-Blockchain Interactions", arXiv 2403.07248 (trusted bridges and executors); A. Penzkofer,
   F. Cassez, "CATs: Secure Blockchain Interoperability with Cross-chain Atomic Transactions", arXiv 2607.05387 (one
   shared confirmation layer, the single-arbiter case). None states a trade-off between the safety and the liveness of
   the coordinating chains.

10. **Sharding.** B. David, B. Magri, C. Matt, J. B. Nielsen, D. Tschudi, "GearBox", ePrint 2021/211 [ABS; PART the
    paragraph on cross-shard communication]: shards that are always safe and may lose liveness, with "special care ...
    since shards could lose liveness during a cross-shard transaction", resolved through a control chain that is always
    safe and live, so again one trusted arbiter. Z. Avarikioti, A. Desjardins, L. Kokoris-Kogias, R. Wattenhofer, "Divide
    & Scale", arXiv 1910.10434 [PART Theorems 10 to 13]: bounds on scaling, none on commit.

### Verdict

- **The lower bound for commit: new in this setting.** I found no statement of l > m/2 and s ≥ 2(m − l) + 1, or of an
  equivalent quorum-intersection condition, for an atomic commit whose coordinators are instances that may be unsafe or
  dead. The inequality itself is known for consensus (Lamport) and for ledgers composed of ledgers (Tas–Tse–Wang, whose
  statement and whose one-sentence reason are the paper's). Heterogeneous Paxos has the intersection condition in general
  form and applies it to cross-domain commits without a counting statement.
- **Attainment: known, up to a short step.** [INFERRED, not written anywhere I found] Take the overlay ledger of
  Tas–Tse–Wang, Theorem 1, built on the m arbiters, as the single arbiter of the paper's protocol. It is safe when s
  arbiters are and live when l are, for every pair the inequality allows. The paper's own construction (Castro–Liskov
  among the arbiters) is a different route to the same points. The sentence "Every such point is attained" should credit
  Theorem 1 of Tas–Tse–Wang for the fact, and keep the paper's protocol as its proof if wanted. The extreme point
  (m, 1, m) for ledgers is interchain timestamping.
- **Two smaller points the related work should add:** Küpçü–Lysyanskaya for the failure of independent deciders, and
  Charlotte/Heterogeneous Paxos for the corner in which the participants are their own arbiters.
- **Could not determine:** whether the database literature on Byzantine commit (replicated coordinators after Zhao 2007:
  AHL, ByShard, SharPer, RingBFT) states a coordinator trade-off. Those papers were not opened; by their abstracts as I
  remember them they assume every shard safe, which is not evidence.

---

## (b) Evidence that convicts members across roster changes without executing the ledger

### Closest works

1. **A. Shamis et al., "IA-CCF: Individual Accountability for Permissioned Ledgers", arXiv 2105.13116v2.**
   [ABS; GREP replay, re-execut, governance] Confirms `rewrite/NOTES.md`: "anyone can act as an auditor: they replay the
   ledger", and the enforcer obtains "the relevant ledger fragment, and replays" it. Membership changes are governance
   transactions; "A receipt therefore includes the ledger index of the last governance transaction, and clients must
   obtain the receipt of this governance transaction and all those preceding it." So IA-CCF also has the walk from a
   genesis transaction along signed changes of the replica set (question (d)).

2. **V. Buterin et al., "Combining GHOST and Casper" (Gasper), arXiv 2003.03052.** [PART §8 "Safety – Dynamic Validator
   Sets"] Lemma 8.2: with validators that enter and leave, two conflicting finalized blocks yield two justified blocks and
   "2 subsets V1 ⊂ V(BL), V2 ⊂ V(BR), each with weight at least 2/3 of the stake of its corresponding attestation epoch,
   such that their intersection V1 ∩ V2 violates (S1) or (S2)". The theorem after it bounds the weight of that
   intersection below by w(VL)/3 minus a combination of the activations and exits between the sets. This is evidence
   across validator sets with no execution, from signatures alone. It needs the two sets to overlap, and it is empty when
   they are disjoint, which is the case of the paper's section "When two rosters certified the outcomes". The paper cites Casper's Section 3 for the same idea;
   Gasper's §8 is the quantitative statement and should be cited with it.

3. **O. Ciobotaru, F. Shirazi, A. Stewart, S. Vasilyev, "Accountable Light Client Systems for Proof-of-Stake Blockchains",
   ePrint 2022/1205.** [ABS; PART §1, Definitions 19, 20] In the mirror. A light client that follows "an iterative chain of
   proofs [that] starts from the initial validator set and ends with the current validator set" and is accountable: "if
   the light client verifier is misled and the transcript of its communication is given to the network then one can
   identify a large number (e.g. 1/3) of misbehaving consensus participants". The definition of accountability
   completeness asks for a decided message m′ "from the same epoch as m" and outputs "a subset of misbehaving signers
   S ⊆ PK_i in the same epoch". So it convicts inside one epoch, which includes two conflicting hand-offs of one committee
   (the first two cases of the paper's judge), from signatures and with no execution. It has no statement for two
   incompatible statements certified by different committees. It also observes that threshold signatures with a fixed
   public key cannot say "which validator set misbehaved".

4. **CometBFT specification, "Light client: fork accountability"** (cometbft/spec/light-client/accountability, read
   through a fetched summary with quotations, not line by line). Lists attacks on a light client. The *lunatic validator*
   "agrees to sign commit messages for arbitrary application state"; *phantom validators* "vote ... in heights in which
   they are not part of [the validator set]" during their unbonding period, and "Phantom validator evidence has been
   removed from implementation"; for equivocation "Creating evidence of misbehavior is simple", for amnesia one needs more
   of the message history. A lunatic header is detected by comparing "the forged header and the canonical header from the
   chain", that is by a full node that has executed. The lunatic case is the paper's third case (a closing digest whose
   state does not result from its blocks). S. Braithwaite et al., "A Tendermint Light Client", arXiv 2010.07031 [ABS;
   PART security model, Proposition 1] states the model and writes "We leave fork detection to future work."

5. **S. Agrawal, J. Neu, E. N. Tas, D. Zindros, "Proofs of Proof-of-Stake with Sublinear Complexity", arXiv 2209.08673.** [ABS; PART §1 overview] When two provers disagree about the sequence of committees, "the client focuses
   on the first point of disagreement in their hash sequences, and asks each prover to provide the respective handover
   signatures", found by a bisection game over a Merkle tree of epochs. This is the nearest published form of the paper's
   "follow the record and look where it breaks off": locate the first epoch at which two histories part and check that
   epoch alone. Its purpose is to find the truthful prover under an honest-majority assumption for every committee, not
   to convict committee members.

6. **E. N. Tas, D. Tse, F. Gai, S. Kannan, M. A. Maddah-Ali, F. Yu, "Bitcoin-Enhanced Proof-of-Stake Security:
   Possibilities and Impossibilities", arXiv 2207.08392v7.** [PART §III Definition 2, §IV-B, Theorem 1]
   Theorem 1: "Assuming common knowledge of the initial set of active validators, without additional trust assumptions,
   no PoS protocol provides both f_s-slashable-safety and f_l-T_fin-liveness for any f_s, f_l > 0 and T_fin < ∞." The
   reason given: after a posterior corruption a late-coming client "cannot distinguish the attack chain from the
   canonical one", and although it "might notice that the old validators ... violated the protocol rules by signing
   conflicting blocks, these validators are not slashable as they have already withdrawn their stake." This is the limit
   that the paper's (S2) and its "three ways of meeting (S2)" respond to. It is consistent with the paper: evidence
   against a retired roster exists, and nothing is staked.

7. **Accountability with reconfiguration as repair, inside one configuration.** L. Freitas de Souza, P. Kuznetsov,
   T. Rieutord, S. Tucci-Piergiovanni, "Accountability and Reconfiguration: Self-Healing Lattice Agreement", arXiv
   2105.04909 (OPODIS 2021) [ABS; PART §1]: "as soon as two correct users learn two incomparable values, they also obtain
   a proof of misbehavior of all replicas that signed both values", then the system is reconfigured; superseded
   configurations are made harmless by forward-secure signatures, not judged. A. Ranchal-Pedrosa, V. Gramoli, "ZLB: A
   Blockchain to Tolerate Colluding Majorities", arXiv 2007.10541v3 [PART membership change, appendix on coalition
   attacks]: proofs of fraud from conflicting certificates of one committee, followed by an exclusion consensus.
   BlueBottle (van der Vos et al., arXiv 2511.15361, in paperbin) [ABS; GREP reconfig, epoch]: a guard layer "identifies
   f_c + 1 provably faulty core validators and reconfigures". In all three the evidence is two signed statements of one
   configuration.

8. **Prevention instead of evidence.** P. Kuznetsov, A. Tonkikh, "Asynchronous Reconfiguration with Byzantine Failures",
   arXiv 2005.13499 [ABS; GREP]: forward-secure signatures so that "superseded and possibly compromised
   configurations are harmless" (the "I still work here" attack and the "slow reader"); S. Steinhoff, C. Stathakopoulou,
   M. Pavlovic, M. Vukolić, "BMS", arXiv 2109.03913 [ABS]: a membership service on another chain; S. Azouvi, G. Danezis,
   V. Nikolaenko, "Winkle", ePrint 2019/1440 [ABS]: checkpoints confirmed by clients' coins; L. K. L. Ng et al., "A
   Plug-and-Play Long-Range Defense System for Proof-of-Stake Blockchains", ePrint 2024/684 [ABS]: external servers with
   proofs of sequential work. These are other ways of meeting the paper's (S2); the paper's third way ("members erase their
   keys on retiring") is the forward-secure signature of Kuznetsov–Tonkikh and should cite it.

9. **Forensics for a fixed committee** [GREP reconfigur, validator set chang, epoch chang, rotat, long-range: no hits
   on changing committees]: P. Sheng, G. Wang, K. Nayak, S. Kannan, P. Viswanath, "BFT Protocol Forensics", arXiv
   2010.06785v5 [ABS] ("forensic support of BFT protocols depends heavily on minor implementation details"); the same
   authors, "Player-Replaceability and Forensic Support are Two Sides of the Same (Crypto) Coin", ePrint 2022/1513;
   J. Neu, E. N. Tas, D. Tse, "The Availability-Accountability Dilemma and its Resolution via Accountability Gadgets",
   ePrint 2021/628, and "Short Paper: Accountable Safety Implies Finality", ePrint 2023/1301; A. Stewart,
   E. Kokoris-Kogias, "GRANDPA", arXiv 2007.01560 [PART §4 properties] ("Accountable Safety: If blocks on different chains
   are finalised, then we can identify at least f + 1 Byzantine voters"; no treatment of authority-set changes in the
   paper's text).

### Verdict

- **"Evidence across rosters" as such: known**, in three forms: by executing the ledger again (IA-CCF); by the
  intersection of overlapping validator sets, with a quantitative loss per activation and exit (Casper §3, Gasper §8); and
  for conflicting statements of one committee anywhere along a chain of hand-offs (Ciobotaru et al.).
- **Evidence when two disjoint rosters certified incompatible statements, found by opening one record under the closing
  digests and executing nothing: new, as far as this search shows.** Its parts have relatives: the lunatic-validator case
  of the CometBFT specification (which is detected by executing full nodes), and the bisection to the first disagreeing
  epoch in proofs of proof-of-stake (which serves another purpose). No work found combines them into a rule that convicts
  at least 2κ − n members of one named roster and never an honest one. The paper's claim "We have not seen elsewhere:
  evidence across rosters without execution" should be narrowed to this case and should name Gasper §8 and Ciobotaru et
  al. as the cases that are known.
- The search did not cover: the accountability literature of rollups and fraud proofs (one-step proofs after bisection),
  where "convict without re-executing everything" is routine for a sequencer, and which a referee may raise; and
  forward citations of IA-CCF.

---

## (c) Per-step atomicity does not bound how often an unsafe instance sells one object

### Closest works

1. **A. Singh, P. Fonseca, P. Kuznetsov, R. Rodrigues, P. Maniatis, "Zeno: Eventually Consistent Byzantine-Fault
   Tolerance", NSDI 2009.** [PART §3 and the safety properties before the proof sketch] "We also limit the total number
   of divergent histories, which in the case of Zeno cannot exceed, at any time, ⌊(N − |failed|)/(f + 1 − |failed|)⌋,
   where |failed| is the current number of failed servers, N is the total number of servers". This is the count of
   Theorem B.1(b), ⌊(n − b)/(κ − b)⌋, for quorums of size κ = f + 1: each divergent history needs κ − b honest members
   of its own.

2. **A. Ranchal-Pedrosa, V. Gramoli, "ZLB", arXiv 2007.10541v3.** [PART §4 reconciliation, appendix on the coalition
   attack] "one can derive the maximum number of branches from the bound a ≤ (n − (f − q))/(⌈2n/3⌉ − (f − q)) [Zeno]",
   with f − q the number of deceitful replicas, and "Attackers can fork into a branches, and try to spend multiple times
   an amount G (per block) ..., obtaining a maximum gain of (a − 1)G". This is the same count at κ = ⌈2n/3⌉, stated as a
   bound on double spending, with the example "for a deceitful ratio of δ = 0.5, a = 3" (the paper's "three at sixteen"
   of 31).

3. **P. Gaži, A. Kiayias, D. Zindros, "Proof-of-Stake Sidechains", ePrint 2018/1239.** [ABS; PART §1, the
   firewall definition] The firewall property: "a catastrophic failure in one of the chains, such as a violation of its
   security assumptions, does not make the other chains vulnerable providing a sense of limited liability"; formally the
   transactions on the uncompromised ledgers are a valid projection of some word of each asset's validity language. This
   is the published form of Result 6 ("who can lose what"): damage is contained to those who accept the failed chain's
   assets. It does not count how many counterparties one object can be sold to, because each buyer's ledger stays valid.

4. **Single-shard takeover.** R. Han, J. Yu, H. Lin, S. Chen, P. Esteves-Veríssimo, "On the Security and Performance of
   Blockchain Sharding", ePrint 2021/1276 [ABS; PART membership layer]: "the adversary can launch the single-shard
   takeover attack (aka 1% attack) ... compromising the shard's consensus"; Divide & Scale, Theorem 10 [PART]: no robust
   sharded ledger "against an adaptive adversary ... controlling f ≥ n/m". The sharding literature treats an unsafe shard
   as the loss of the whole system, and avoids it by sampling; it does not ask what one unsafe shard can do to the others
   per transaction. Byzcuit (already cited; not reopened) is about replay within safe shards.

5. **Bridge incidents.** M. Ahmadvand, P. Dobaczewski, C. Bouzerand, "Lessons Not Learned: Why Cross-Chain Bridges Keep
   Losing Billions the Same Way", arXiv 2611.12252 (in paperbin) [ABS; GREP quorum, verifier-set]: 72 incidents, with
   "Quorum compromise" a recurring class; "A token is only as safe as its weakest deployment if all its deployments share
   one backing." Empirical, no count.

### Verdict

- **Part (a) of Theorem B.1 (an instance with κ or more corrupt members sells without limit, each lane atomic): known in
  substance**, as the reason for the firewall property and for the fear of shard takeover. I found it nowhere as a
  theorem about lane-local commit protocols; the statement in that form is new in this setting and elementary.
- **Parts (b) and (c), the count ⌊(n − b)/(κ − b)⌋ and its attainment: known.** It is the bound on divergent histories of
  Zeno (2009) and on branches of ZLB (2020), which ZLB already reads as a bound on double spending. What is new is only
  the application to locks of one object in separate lanes, and the remark that the lock receipts convict but are never
  brought together. **"The bound ... on how often one object can be sold" should leave the list of things "we
  have not seen elsewhere"**, and Appendix B.1 should cite Zeno and ZLB for the count.
- Not searched: the NFT and bridge double-mint literature by name; payment-channel and "double-spend across shards"
  papers in IEEE venues.

---

## (d) The anchor and the threshold rule

### Closest works

1. **IBC, ICS-07 Tendermint client** (cosmos/ibc spec, read through a fetched summary with quotations). Client state has
   a `trustLevel`, a `trustingPeriod` and an `unbondingPeriod`; initialisation asserts
   "clientState.trustingPeriod < clientState.unbondingPeriod" and "clientState.trustLevel >= 1/3 &&
   clientState.trustLevel <= 1", and "requires a (subjectively chosen) latest consensus state, including the full
   validator set". A header update names its trusted validator set and is checked against the stored one
   ("hash(header.trustedValidatorSet) == consensusState.nextValidatorsHash"). Misbehaviour is "two headers at the same
   height both of which the light client would have considered valid", and it freezes the client. So: the anchor is a
   subjectively chosen consensus state per client; the threshold is a *fraction* fixed per client, that is a rule and not
   a number; and each connection is bound to one client. The spec does not discuss what goes wrong when two parties' clients of
   one chain share recorded successors, which is the paper's runs H10, H11 and H18; in IBC each client keeps its own
   consensus states, so the question does not arise in that form.

2. **S. Braithwaite, E. Buchman, I. Khoffi, I. Konnov, Z. Milosevic, R. Ruetschi, J. Widder, "A Tendermint Light
   Client", arXiv 2010.07031.** [ABS; PART security model, Proposition 1] The Tendermint security model: the validators
   named as next in a block are correct "for the duration of the trusting period, a duration which is less than the
   unbonding period". Skipping verification accepts a header whose signers hold more than 1/3 of the voting power of a
   trusted next-validator set whose block is younger than the trusting period (Proposition 1). Voting power, so the
   rule is a fraction of a changing total. Formalized in TLA+ and model-checked.

3. **Ethereum, Altair light-client sync protocol** (consensus-specs, `sync-protocol.md`, read through a fetched summary
   with quotations). `initialize_light_client_store` starts "with a received LightClientBootstrap derived from a given
   trusted_block_root"; an update is applied on "get_set_bit_count(sync_committee_bits) * 3 >= len(sync_committee_bits) *
   2"; the next sync committee is learned from a Merkle branch in a header signed by the current one;
   `MIN_SYNC_COMMITTEE_PARTICIPANTS` is 1 for validity, and a force-update after `UPDATE_TIMEOUT` may apply the best
   update seen "if light client sync appears stuck". The document says nothing on slashing or weak subjectivity. The
   committee has a fixed size, so the question of a changing quorum does not arise.

4. **Ciobotaru et al., ePrint 2022/1205** (as in (b)3) [PART Definition 19]: "Light client verifiers have access to a
   genesis summary ..., which is a well defined deterministic function of the genesis state". P. Chatzigiannis,
   F. Baldimtsi, K. Chalkias, "SoK: Blockchain Light Clients", ePrint 2021/1657 [GREP checkpoint, genesis, long-range]:
   assumes a "Trusted genesis block", notes "intermediate checkpoints so that clients are not referring to the genesis
   block", and lists long-range attacks under validator-set changes as an open consideration. IA-CCF (as in (b)1): the
   genesis transaction and the chain of governance receipts.

5. **Agrawal et al., arXiv 2209.08673** (as in (b)5): sync committees and handover messages; "Instead of key-evolving
   signatures, Ethereum relies on a concept called weak subjectivity."

6. **Bridge audits.** The rubric of Ahmadvand et al. (as in (c)5) has "Q3 Verifier-set control. Who can replace the
   verification path?" and "Q6 Release threshold. M-of-N on the fund-releasing path". These are the paper's two questions
   asked of deployed bridges, without a model.

### Verdict

- **Known:** a trusted starting point chosen by the verifier (IBC, Altair, genesis summaries, IA-CCF); a walk along signed
  hand-offs; a trusting period shorter than the time for which the old set stays answerable (Tendermint, IBC); the
  threshold as a fraction of the current set (IBC `trustLevel`, Tendermint voting power, Altair 2/3). The paper already
  attributes the trusting period. It should attribute the fraction as well: "F fixes a rule, not a number" is IBC's
  `trustLevel`.
- **New in this setting, as far as this search shows:** the executions that force each clause when *several lanes share
  one verifier's record of an instance* (a stranger's lane with a made-up roster or a made-up quorum of one: H10, H11,
  H18), the closing digest carried in every finality message (H6, H7), and a machine-checked proof that the clauses
  suffice. No specification or paper I opened states these failures or proves a set of rules sufficient across hand-offs
  with corruptible retired rosters. The TLA+ work on the Tendermint light client proves its verification under the
  trusting-period model for one client and leaves fork detection out.
- **Could not determine:** whether bridge audit reports (not papers) describe the shared-record failures. Poly Network's
  2021 loss was a replacement of the verifier set through a cross-chain message, by the common account; I did not open a
  primary report, so the paper should not cite it from this note. Diem's waypoints and epoch-change proofs, Algorand
  state proofs, and Polkadot's authority-set hand-offs (BEEFY) were not opened.

---

## What the paper's "What is new" paragraph should become

Unchanged: the chain with participants that check every link; the rules with the executions that force them and the
machine-checked proof.

To change:
1. "the transfer of (2) to a commit with active participants": keep as new in this setting; add that the attainment also
   follows from Theorem 1 of Tas–Tse–Wang.
2. "evidence across rosters without execution": narrow to rosters that share no signer; cite Gasper §8 and Ciobotaru et
   al. for what is known.
3. "the bound ... on how often one object can be sold": move to "known" with Zeno and ZLB; keep as new only the remark
   that atomicity per lane neither prevents the double sale nor brings the two convicting receipts together.
4. Add Küpçü–Lysyanskaya, Charlotte and Heterogeneous Paxos, the firewall property, Kuznetsov–Tonkikh, and the
   impossibility of Tas et al. for slashable safety to the related work.
