# Atomic commit paper: claims, evidence, pending

Draft v0.1.0 of "Who Must Be Safe for an Atomic Step?" (`main.tex`, `refs.bib`, `main.pdf`), 22 December 2026, from
`docs/design/atomic-commit.md`. This file maps every claim in the draft to its evidence and lists what is pending. It is
a working note, not part of the paper.

Roots: `M/` = `docs/design/scripts/atomic-commit/` in this repository. `D` = `docs/design/atomic-commit.md`. "paperbin" =
the local paper library; "mirror" = the local IACR ePrint mirror.

Tags: **PAPER** proved on paper in the draft. **REF** the proof was checked by the referee of `REFEREE.md`, who did not
write it. **REF2** checked by the second reader of `SECOND-READER.md`. **REF3** checked by the third reader of `READER-3.md`.
**REF4** checked by the fourth reader of `READER-4.md`.
**NEW** read by nobody but the reader who wrote it.
**MECH** machine-checked in Isabelle/HOL: `proofs/atomic-commit/`, with the table of theorems in `MECHANIZED.md`, against `main.tex` at commit 2461f1f.
**RAN n** section n of `M/run.out`. **READ-ME** the cited part of the primary source was read for this draft.
**ABSTRACT** only the abstract was read. **READ-LANE** a sibling design file read it and I rely on that. **ARGUED**
reasoning without a proof.

## Pending before deposit

1. **What nobody but its writer has read (NEW).** The mechanization settled the statements of round 4 (Lemma 20, Proposition 22, Lemma 24, the count in Theorem 10(iii)). What remains
   unread is prose and the parts the mechanization assumes or does not reach. In order of risk:
   - **First: Section 4.6 and Table 3 (which statements are machine-checked).** Compare each row with `MECHANIZED.md` and with the theorem it names. The paper must not claim more than the theorem says.
   - Lemma 24 in its general form: the definition of a record that a statement leaves, the list of five kinds of pairs before the lemma, and the paper's proof. The statement is MECH (`evidence_across_rosters`,
     `lemma_24`, `participant_pairs_across_rosters`); the wording of the records in the paper was written from the definitions `gone`, `applied_here`, `held`, `record_of` and has had no reader.
   - Section 4, opening paragraph, and Theorems 3 and 6 with "steady" in place of "safe". Proposition 22 in three parts.
   - Section 7.4: the paragraph on the moment at which a verifier acts, and the paragraph on service and F's rule.
   - Section 7.3: dictionaries placed by key, the tree of blocks, the paragraph on lanes that a planted state blocks. The mechanization assumes these (a record is a function of its key).
   - Proposition 23(c): the proof in the paper. Only its decisive step is MECH.
   - Left over from the third reader's repairs: Section 6, the sentence on an unsafe joint holder; Section 8.1, that only the owner that F names may freeze.
1a. **Paper and mechanization, where they differ.**
   - The theories were checked against commit 2461f1f. Since then the paper took their four repairs (counted size, the moment in (S2), service and F's rule, the two citations in the proof of Theorem 25) and restated
     Theorem 3, Theorem 6, Theorem 10(iii), Proposition 22 and Lemma 24. Nobody has compared the new wording with the theories line by line.
   - Theorem 3, second sentence: the paper asks of the arbiter a true anchor and (S2). `theorem_3_agreement` and `proposition_22b_accepted` assume `safe_for`, which adds that the arbiter is steady. `MECHANIZED.md` says the
     proof does not use it, and `proposition_22_fence` has the weaker form for one instance. To do in the theories: restate the two lane theorems with `true_of` and `S2` only. Table 3 of the paper says what is assumed now.
   - Theorem 13(b): the count is MECH; its link to Theorem 6 (a lane with a commit has a lock receipt) is not joined in the theories.
   - Theorem 25(b) with participants that are only steady has one more case (`theorem_25b`, case `itself`). The paper states it for safe participants.
   - Lemma 24 for two locks is stated in the paper for two lanes with one anchor and one rule for the instance, as `participant_pairs_across_rosters` has it.
   - In the theories signatures and hashes are perfect, a member that restores an old record counts as corrupt, and `honest_checks` is an assumption of the locale `lanes`. Section 4.6 says so.
   - The Python model does not run the judge on the pairs of a participant.
2. **The four reports describe earlier drafts.** `REFEREE.md`: commit dec3966. `SECOND-READER.md`: commit 48d7968. `READER-3.md`: commit a3d5795. `READER-4.md`: commit 5004695; its
   numbers are current up to 23, and its 24 is 25.
   Statement numbers up to 19 are current for the second and third. After that: old 20 is 21, 21 is 22, 22 is 25, 23 is 26; Lemma 20, Proposition 23 and Lemma 24 are new.
   For the first: old 12 is 13, 13 is 14, 14 is 15, 15 is 16, 16 is 17, 17 is 18, 18 is 21, 19 is 22, 20 is 25, 21 is 26.
3. **Reading gaps that remain.**
   - Guerraoui 1995: abstract only. The paper cites it for the two statements in its abstract.
   - Guerraoui-Wang 2017: abstract, Section 1 and Section 2 (definitions) read; no proofs.
   - Skeen 1981: abstract, assumptions, the fundamental nonblocking theorem, its corollary and the lemma read; the
     termination protocols (its Sections 5 and 6) not.
   - Tas-Tse-Wang: Sections 1 to 6.1 and Appendices F.1 and F.4 read. F.2 and F.3 not.
   - Lamport 2002: read in full (three pages). It calls its theorems approximate and defers precise proofs. The later
     report MSR-TR-2004-72 (journal version 2006) covers non-Byzantine failures only and says so; the paper therefore
     cites the 2002 note for N > 2F + M. The note credits Castro and Liskov with an algorithm that meets the bound.
   - UpRight: introduction, its Section 2 and the paragraph with the node counts read. Flexible BFT: abstract, Sections 1
     to 3 in part. Castro-Liskov: abstract and the view-change parts by search; cited as the classical protocol.
   - Zhao 2007: Sections 1 to 3.2 read. Mohan-Strong-Finkelstein and Rothermel-Pappe are known only through it and are
     not cited.
   - Chainspace: threat model, S-BAC theorems, Security Theorem 3 with proof read.
   - XCLAIM: Section IV-B/C and the model paragraph with the exchange-rate oracle read; Section V by search only.
   - IBC: ICS-7, ICS-4 (timeouts), ICS-2 (definitions) read. ICS-20 not read.
   - Sheng et al. (forensics), Alpos et al., Al-Bataineh, Shapiro, Lewis-Pye-Shapiro, Chung-Liu-Zhang, Xue-Herlihy,
     Herlihy 2018: abstracts only.
   - Civit et al.: the opening of Section 4 (the ratifier) read. Orcaella: one sentence on the post-vote rule checked;
     the rest READ-LANE via `docs/design/core-v3.md`. "Including one whose own messages are not signed" in Section 11 is
     an inference from "closed-box".
   - Not cited and worth a decision: van Glabbeek et al. (arXiv 1912.04513, cross-chain payment, impossibility without
     synchrony) and Penzkofer-Cassez (arXiv 2607.05387, one coordination layer assumed safe). Only the abstract of the
     first and parts of the second were read.
   - The search for a prior statement of the bound for atomic commit covered paperbin and the web. The mirror has no
     title index that could be searched.
4. **References not checked against a primary copy.**
   - FIPS 204: no local copy. The 3,309-byte ML-DSA-65 signature is taken from sibling papers and `aggregation.md`.
   - Dwork-Lynch-Stockmeyer 1988: metadata from the reference list of Gray-Lamport. Not opened.
   - Gray-Lamport: the arXiv version was read; the journal details are from Guerraoui-Wang's reference list.
   - UpRight: pages from the publisher's metadata.
   - Dovetail: local preprint, cited as "Preprint, 2026". IBC: cited by repository URL with an access date.
   - `arlynx2026when` is an undeposited sibling preprint.
5. **Evidence gaps the paper states and does not close** (Section 13): evidence across rosters when a closing state cannot be opened; evidence for a forked
   history; no theorem for unsafe arbiters that keep answering; evidence, latency and roster changes for the protocol of
   Theorem 12.
6. **Differences between the paper's protocol and the model.**
   - `model.py` has no heights. A deadline and a last lock height are events. `cross.py` has heights at the first arbiter
     and last heights as events.
   - Lock receipts are in a global pool, so the relay's finding them on the arbiter's chain is not modelled.
   - Dictionaries are modelled alone (`dictionary.py`), with hashes as terms. In the lanes a safe instance simply remembers and answers.
     That refusals in a table grow with a stranger's lanes is a count, not a search.
   - `follow.py`, first part: the verifier starts from an entry chosen by the rule under test; false entries are two sequences at most, one per verifier.
     No roster is corrupted there, and the fence is not tested there. Roster changes of size are counts of members, with exactly f Byzantine.
     Its fourth part samples and has no stranger's lane.
   - `combined.py` combines false anchors with late corruption, for rosters of four with one Byzantine member. The honest members of a later roster join together, links that no walk of the lane and no
     fence condition reads are not stored, and termination is not checked. Changes of size are only in `follow.py`.
   - `evidence.py`, third part: sizes and lists of keys are counts, with no lane.
   - `evidence.py` is about the first arbiter. The endorsements of a later arbiter follow the same argument and are not run. Its judge is given the epochs of the statements, not two walks that part.
   - `inherited` in `dictionary.py` has one object and three lanes on two versions.
   - With f members silent, a threshold above the quorum blocks a lane under either kind of rule; `run.out` section 13 lists those runs (A3), the tables do not.
   - The seven-key list and the depth-three tree of `dictionary.py` are small. The argument for the tree does not depend on the size.
   - Thresholds are absent, and unsafe instances certify anything, so Theorem 13(b) is checked only by the count in
     `signers.py`.
   - `roster.py`: a statement that is under a closing digest is marked genuine; the verifier is given that fact in place
     of a path. One hand-off each for one participant and the arbiter; the joiner model has up to three hand-offs and no lane, and one honest member
     stands for a roster.
   - Exit: in `model.py` every live locked participant owes a freeze; in `cross.py` a freeze is owed only when another
     participant is seen to be out.
   - Joint holding in `model.py` (rows D4 to D6) asks for the second signature on locks only; `cross.py` (rows D9, J)
     asks for it on every statement.
   - `tradeoff.py`, second part: coordinators, Lambda and time are not modelled, and there are three views. Its third part
     simulates termination for m = 3, l = 2 on sampled schedules. `views.py` enumerates one view for m = 3, 4, 5 after the reduction stated in Section 10,
     and samples whole runs. `whole.py` enumerates whole runs without the reduction for (m, l) = (2, 2) and (3, 2), stabilization by view 1 or 2, and leaves out outcomes. (3, 3) needs more than 9.5 GB and was not finished.
   - Effects are not modelled. Rows E3 and part of E4 use the thin sweep. The refusal of a far deadline is not modelled.
7. **Dropped from the design file and not in the paper:** early fail on a certified refusal or a withdrawal; the label that
   binds a sealed payload to its lane; the per-receipt byte table from `aggregation.md`.
8. **Sibling files.** `D`, `open-problems.md` (A.1, A.4 items 2 and 5), `architecture-v2.md` (2.4 and the tables that quote it),
   `core-v3.md` (0 item 3, 1.4, 1.6 item 1) and `aggregation.md` (5.4) are corrected. The RATIFY message now signs the closing digest of the epoch before; no
   implementation has been checked against that, nor against the rule that a digest adds a block to it.
9. **Companion archive.** To assemble: `M/` with `run.out`, `REFEREE.md`, `SECOND-READER.md`, `READER-3.md`, `READER-4.md`, `MECHANIZED.md` and `proofs/atomic-commit/`. Then add the phrase "and the internal review
   reports" to the reproducibility paragraph as in the sibling papers.
10. **Run record, for the archive README.** `python3 -I run.py > run.out`, 17 minutes on a laptop with Python 3.15 (sections 1 to 14 about eight minutes); section 17 needs several GB.
    `run.out` is from one run. `run.py` exits non-zero if any result differs from its prediction.
11. **Machine-checking.** See the tag MECH, item 1a and `MECHANIZED.md`. Not reached: Theorems 7, 9, 11, 12, 13(a), (c), 15, 25(c), (d); Propositions 5, 8, 14, 16 to 19, 21, 23(a), (b), 26.

## Claims and evidence

| Claim (paper) | Evidence |
|---|---|
| Lemma 1 (one chain), Lemma 2 (contradiction convicts) | MECH. PAPER, REF, REF2, REF3, REF4. Lemma 2 enumerated for n = 4, 6, 7: RAN 9. The start of the epoch: RAN 13 (rows G1 to G4). Positions compared with the length: NEW, RAN 14 (row K5) |
| The threshold rule | REF4. RAN 13 (rows H13 to H16). The two conditions on a threshold, sound numbers, the counted size: MECH (`Thresholds`), RAN 16 (rows G8, G9) |
| The list of contradictory pairs | MECH, from every state. PAPER, REF; the hand-off pair and the split of `In` and `Exited`: REF2. `Exited` beside `Out` convicts nobody: RAN 10 |
| Remark: f + 1 signatures give no evidence; one restored member is convicted | RAN 9. Herlihy-Liskov-Shrira's f + 1: READ-ME, their Section 6.5 |
| Theorem 3 (agreement) | MECH for steady participants and a safe arbiter (item 1a). PAPER, REF; with "steady": NEW. RAN 1 (row B), RAN 10 (row X) |
| Corollary 4 (participants as arbiters) | MECH. PAPER, REF with the condition of one threshold per instance. RAN 1 (row O) |
| Proposition 5 | PAPER, REF. RAN 4a |
| Theorem 6 (validity) | MECH. PAPER, REF. RAN 1; without the check: RAN 5f (row V1) |
| Theorem 7 (termination) | PAPER, REF, REF2. The models have no time; RAN 1 and 10 give "A3 fails iff an arbiter is dead" |
| Remark on unsafe arbiters that answer | ARGUED, and RAN 1 |
| Proposition 8 | PAPER, REF. RAN 4b |
| Theorem 9 (non-triviality) | PAPER, REF. RAN 2 (row N) |
| Theorem 10 (containment) | PAPER, REF. (iii): MECH for lanes without the exit, RAN 1, 10. (i), (ii): not modelled |
| Theorem 11 (liveness trade-off) | PAPER, REF. The proof run on random protocols: RAN 11 (row T1). The remark on delivery and the fair rule: REF2 |
| The bound is Lamport's and known to be attained | READ-ME: his note, Approximate Theorem 1; UpRight; Flexible BFT; Tas-Tse-Wang |
| Theorem 12 (every point is attained) | PAPER. Agreement: REF2, and RAN 11 with three views (row T2). Termination: REF3; REF4; simulated in RAN 11 (row T3), one view enumerated and whole runs sampled in RAN 12 (rows T4, T5), whole runs enumerated for l = 2 in RAN 17 (rows T7, T8). Clause for two outcomes: REF4, RAN 12 (row T6) |
| Theorem 13(a) (N steps) | PAPER, REF. N = 2: RAN 4c (row D1) |
| Theorem 13(b), (c) (the number of victims) | PAPER, (b) REF2 and its count MECH, (c) after REF2 and not read by REF3. RAN 9, last lines. The figures for n = 31 are arithmetic |
| Proposition 14 and its limit | PAPER, REF. RAN 4f, 4g (row D7); the next version: RAN 10 (row D8) |
| Co-signed locks are not enough | RAN 4d, 4e, 4i (row D3) |
| Theorem 15 (joint holding) | PAPER, REF; the clause on the identifier: REF2. RAN 4j to 4m (rows D4 to D6), RAN 10 (row D9) |
| Joint holding: the copies part; it does not compose with the exit | RAN 10 (rows J0 to J2) |
| Reuse of a version of a jointly held object | RAN 10 (rows J3, J4) |
| Fail on a free object: signature and last height | REF3. RAN 10 (rows F1 to F3) |
| An unsafe joint holder cancels a later operation | NEW. RAN 10 (row J5) |
| Proposition 16 (local timeouts) | PAPER, REF. RAN 5a (row L1) |
| Proposition 17 (independent arbiters) | PAPER, REF. RAN 5b to 5d (rows I1 to I3) |
| Checking only the last arbiter | RAN 5e (row C1) |
| Proposition 18 (pruning) | PAPER, REF as restated. RAN 5g (row P1), RAN 10 (row P2) |
| Proposition 19 (old records) | PAPER, REF2; (b) as restated REF3. RAN 5h to 5j (rows Q1 to Q3) |
| An inherited root; dictionaries placed by key | REF4. RAN 14 (rows K1, K2). The three details for a participant: MECH as rules of the state machine, RAN 14 (row K4). The encoding, the tree of blocks, planted state that blocks a lane: NEW, ARGUED, RAN 14 (row K5) |
| Lemma 20 (forks and closings) | MECH, and that a digest must add a block. PAPER. RAN 13 (rows G5, G6) |
| Proposition 21 (a retired roster) | PAPER, REF as restated. RAN 8, rules "none" and "track" (rows H1, H2) |
| (V2), closed histories stay usable | RAN 8, (b) and (c) (rows H3 to H5) |
| Proposition 22 (the fence), "steady", "safe for a lane" | MECH, all parts, the condition after it, and that (S1) and (S2) are each needed. PAPER; the wording in three parts: NEW. RAN 8 (rows H3, H4; H6 to H9 for joining members), RAN 13 (row H16), RAN 15 (rows H17, H19, H20) |
| Proposition 23 (three shortcuts) | PAPER. (a), (b): REF4, RAN 13 (rows H10 to H15). (c): its decisive step MECH (`numbers_in_the_entry_needed`), the proof NEW, RAN 15 (row H18) |
| Lemma 24 (evidence across rosters) | MECH, also for the pairs of a participant. The paper's wording of the records and its proof: NEW. Arbiters' outcomes: RAN 16 (row G7) |
| IBC's trusting period is the window rule | READ-ME: ICS-7 `initialise` and `verifyHeader` |
| Theorem 25 (exit) | (a), (b): MECH. PAPER, REF; (b) as stated: REF2. RAN 3 (rows E0 to E3), RAN 10 (row X) |
| Participants must remember settled lanes and refusals | RAN 5k (row E5), RAN 10 (rows E7, E8). Refusals in a dictionary: NEW, RAN 14 (row K3) |
| Only the owner that F names may freeze | NEW. RAN 10 (rows E9, E10) |
| One unsafe participant forces the exit | ARGUED, RAN 10 (row E6) |
| Fallback arbiter | RAN 3, lines "X" (row E4). No proof |
| Proposition 26 (sealing) | PAPER, REF, given the release rule. RAN 7a to 7f (rows S1 to S6) |
| Table 4 (replays) | Byzcuit Sections 3 to 6: READ-ME. Rows 1 and 4: RAN 6a to 6c. Rows 2 and 3: ARGUED |
| Cost figures | Arithmetic: 21 x 3,309 B and 67 x 3,309 B. Dovetail's 114 kB: READ-ME, its abstract |
| Tendermint precommit quorums are not sufficient evidence | READ-ME: the Tendermint survey, its Section 2.6.3 and the paragraph on amnesia |
| Related work | item 3 above |

## Table rows and where they are in `run.out`

B, O: section 1. N: section 2. E1, E3, E4: section 3 summary lines; E2: 3a; E0: 3b. E5: 5k. V1: 5f; L1: 5a; I1 to I3: 5b to
5d; C1: 5e; P1: 5g; Q1 to Q3: 5h to 5j. Y1 to Y3: 6a to 6c. D1: 4c; D2: 4d; D7: 4f; D3: 4i; D4: 4j; D5: 4k; D6: 4l. S1 to S6:
7a to 7f. H1, H2: section 8 (a). H3, H4: (a) and (b). H5: (c), rules fence and window. H6 to H9: the last lines of section 8.
X, E6 to E8, F1 to F3, P2, D8, D9, J0 to J5, E9, E10: section 10. T1 to T3: section 11. T4 to T6: section 12. H10 to H16, G1 to G6: section 13. K1 to K5: section 14. H17 to H20: section 15. G7 to G9: section 16. T7, T8: section 17. Rows with several assignments are sums over the lines of a section.
