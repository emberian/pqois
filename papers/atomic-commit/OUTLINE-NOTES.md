# Atomic commit paper: claims, evidence, pending

Draft v0.1.0 of "Who Must Be Safe for an Atomic Step?" (`main.tex`, `refs.bib`, `main.pdf`), 22 December 2026, from
`docs/design/atomic-commit.md`. This file maps every claim in the draft to its evidence and lists what is pending. It is
a working note, not part of the paper.

Roots: `M/` = `docs/design/scripts/atomic-commit/` in this repository. `D` = `docs/design/atomic-commit.md`. "paperbin" =
the local paper library; "mirror" = the local IACR ePrint mirror.

Tags: **PAPER** proved on paper in the draft. **REF** the proof was checked by the referee of `REFEREE.md`, who did not
write it. **REF2** checked by the second reader of `SECOND-READER.md`. **REF3** checked by the third reader of `READER-3.md`.
**NEW** written after all three; nobody but the third reader, who wrote it, has read it.
**RAN n** section n of `M/run.out`. **READ-ME** the cited part of the primary source was read for this draft.
**ABSTRACT** only the abstract was read. **READ-LANE** a sibling design file read it and I rely on that. **ARGUED**
reasoning without a proof.

## Pending before deposit

1. **What nobody but its writer has read (NEW).** The third reader applied their own report, so the repairs have had no
   independent reader. In order of risk:
   - Section 7.4: entries, successors, (V1) and (V2) in their new form, the definition of a true entry, and Proposition 22 (the
     fence) with its new hypothesis and proof. Every use of "safe" across epochs rests on it. Points to attack: a successor recorded in one lane and used in
     another; the case in which a verifier records the successor of a later entry before that of an earlier one.
   - The threshold rule: Section 2.1, the founding record, Theorem 10(iii), Theorem 13(b), Proposition 23(b). Whether any statement still uses one number across epochs.
   - Lemma 2 with "not in the chain of the closing digest that its certificate carries", and (F2) with one H per epoch.
   - Lemma 20 (two closings convict), also for one successor.
   - Section 7.3, an inherited root: that a dictionary placed by key makes *each* pair of Section 3 (and `Out`/`In`) contradictory from *every* inherited state is argued in two sentences there. Go through the pairs.
   - Proposition 23(a), the poisoned anchor. The attack is short and has runs.
   - Theorem 12: the clause for two outcomes in the highest view, the sentence on kept statements, and the paragraph after the proof. The termination proof itself is REF3.
   - Section 8.1: refusals in a dictionary; only the owner that F names may freeze.
   - Section 6: the sentence on an unsafe joint holder.
   - The reduction behind `views.one_view` (one clock, one target), stated in Section 10. The unreduced protocol is only sampled.
2. **The three reports describe earlier drafts.** `REFEREE.md`: commit dec3966. `SECOND-READER.md`: commit 48d7968. `READER-3.md`: commit a3d5795.
   Statement numbers up to 19 are current for the second and third. After that: old 20 is 21, 21 is 22, 22 is 24, 23 is 25; Lemma 20 and Proposition 23 are new.
   For the first: old 12 is 13, 13 is 14, 14 is 15, 15 is 16, 16 is 17, 17 is 18, 18 is 21, 19 is 22, 20 is 24, 21 is 25.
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
5. **Evidence gaps the paper states and does not close** (Section 13): evidence across rosters, except for two closings of one epoch; evidence for a forked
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
   - No run combines a false anchor with a retired roster that is corrupted later. The proof of Proposition 22 covers both.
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
     and samples whole runs. Steps (i) and (ii) of the termination proof have no exhaustive counterpart.
   - Effects are not modelled. Rows E3 and part of E4 use the thin sweep. The refusal of a far deadline is not modelled.
7. **Dropped from the design file and not in the paper:** early fail on a certified refusal or a withdrawal; the label that
   binds a sealed payload to its lane; the per-receipt byte table from `aggregation.md`.
8. **Sibling files.** `D`, `open-problems.md` (A.1, A.4 items 2 and 5), `architecture-v2.md` (2.4 and the tables that quote it),
   `core-v3.md` (0 item 3, 1.4, 1.6 item 1) and `aggregation.md` (5.4) are corrected. The RATIFY message now signs the closing digest of the epoch before; no
   implementation has been checked against that.
9. **Companion archive.** To assemble: `M/` with `run.out`, `REFEREE.md`, `SECOND-READER.md` and `READER-3.md`. Then add the phrase "and the internal review
   reports" to the reproducibility paragraph as in the sibling papers.
10. **Run record, for the archive README.** `python3 -I run.py > run.out`, about eight minutes on a laptop with Python 3.15. `run.py`
    exits non-zero if any result differs from its prediction.
11. **Machine-checking.** Nothing is. The paper names Lemma 2 and Theorem 3 as the first targets.

## Claims and evidence

| Claim (paper) | Evidence |
|---|---|
| Lemma 1 (one chain), Lemma 2 (contradiction convicts) | PAPER, REF, REF2 within one epoch; the restriction to statements of the epoch REF3, its form with the carried closing digest NEW. Lemma 2 enumerated for n = 4, 6, 7: RAN 9. The start of the epoch: RAN 13 (rows G1 to G4) |
| The threshold rule | NEW. RAN 13 (rows H13 to H16) |
| The list of contradictory pairs | PAPER, REF; the hand-off pair and the split of `In` and `Exited`: REF2. `Exited` beside `Out` convicts nobody: RAN 10 |
| Remark: f + 1 signatures give no evidence; one restored member is convicted | RAN 9. Herlihy-Liskov-Shrira's f + 1: READ-ME, their Section 6.5 |
| Theorem 3 (agreement) | PAPER, REF. RAN 1 (row B), RAN 10 (row X) |
| Corollary 4 (participants as arbiters) | PAPER, REF with the condition of one threshold per instance. RAN 1 (row O) |
| Proposition 5 | PAPER, REF. RAN 4a |
| Theorem 6 (validity) | PAPER, REF. RAN 1; without the check: RAN 5f (row V1) |
| Theorem 7 (termination) | PAPER, REF, REF2. The models have no time; RAN 1 and 10 give "A3 fails iff an arbiter is dead" |
| Remark on unsafe arbiters that answer | ARGUED, and RAN 1 |
| Proposition 8 | PAPER, REF. RAN 4b |
| Theorem 9 (non-triviality) | PAPER, REF. RAN 2 (row N) |
| Theorem 10 (containment) | PAPER, REF. (iii): RAN 1, 10. (i), (ii): not modelled |
| Theorem 11 (liveness trade-off) | PAPER, REF. The proof run on random protocols: RAN 11 (row T1). The remark on delivery and the fair rule: REF2 |
| The bound is Lamport's and known to be attained | READ-ME: his note, Approximate Theorem 1; UpRight; Flexible BFT; Tas-Tse-Wang |
| Theorem 12 (every point is attained) | PAPER. Agreement: REF2, and RAN 11 with three views (row T2). Termination: REF3; simulated in RAN 11 (row T3), one view enumerated and whole runs sampled in RAN 12 (rows T4, T5). Clause for two outcomes: NEW, RAN 12 (row T6) |
| Theorem 13(a) (N steps) | PAPER, REF. N = 2: RAN 4c (row D1) |
| Theorem 13(b), (c) (the number of victims) | PAPER, (b) REF2, (c) after REF2 and not read by REF3. RAN 9, last lines. The figures for n = 31 are arithmetic |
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
| An inherited root; dictionaries placed by key | NEW. RAN 14 (rows K1, K2) |
| Lemma 20 (two closings) | PAPER, NEW. RAN 13 (row G5) |
| Proposition 21 (a retired roster) | PAPER, REF as restated. RAN 8, rules "none" and "track" (rows H1, H2) |
| (V2), closed histories stay usable | RAN 8, (b) and (c) (rows H3 to H5) |
| Proposition 22 (the fence) | PAPER. The closing digest in the signed bytes: REF3. Entries, successors and the new hypothesis: NEW. RAN 8 (rows H3, H4; H6 to H9 for joining members), RAN 13 (row H16) |
| Proposition 23 (two shortcuts) | PAPER, NEW. (a) RAN 13 (rows H10 to H12); (b) RAN 13 (rows H13 to H15) |
| IBC's trusting period is the window rule | READ-ME: ICS-7 `initialise` and `verifyHeader` |
| Theorem 24 (exit) | PAPER, REF; (b) as stated: REF2. RAN 3 (rows E0 to E3), RAN 10 (row X) |
| Participants must remember settled lanes and refusals | RAN 5k (row E5), RAN 10 (rows E7, E8). Refusals in a dictionary: NEW, RAN 14 (row K3) |
| Only the owner that F names may freeze | NEW. RAN 10 (rows E9, E10) |
| One unsafe participant forces the exit | ARGUED, RAN 10 (row E6) |
| Fallback arbiter | RAN 3, lines "X" (row E4). No proof |
| Proposition 25 (sealing) | PAPER, REF, given the release rule. RAN 7a to 7f (rows S1 to S6) |
| Table 3 (replays) | Byzcuit Sections 3 to 6: READ-ME. Rows 1 and 4: RAN 6a to 6c. Rows 2 and 3: ARGUED |
| Cost figures | Arithmetic: 21 x 3,309 B and 67 x 3,309 B. Dovetail's 114 kB: READ-ME, its abstract |
| Tendermint precommit quorums are not sufficient evidence | READ-ME: the Tendermint survey, its Section 2.6.3 and the paragraph on amnesia |
| Related work | item 3 above |

## Table rows and where they are in `run.out`

B, O: section 1. N: section 2. E1, E3, E4: section 3 summary lines; E2: 3a; E0: 3b. E5: 5k. V1: 5f; L1: 5a; I1 to I3: 5b to
5d; C1: 5e; P1: 5g; Q1 to Q3: 5h to 5j. Y1 to Y3: 6a to 6c. D1: 4c; D2: 4d; D7: 4f; D3: 4i; D4: 4j; D5: 4k; D6: 4l. S1 to S6:
7a to 7f. H1, H2: section 8 (a). H3, H4: (a) and (b). H5: (c), rules fence and window. H6 to H9: the last lines of section 8.
X, E6 to E8, F1 to F3, P2, D8, D9, J0 to J5, E9, E10: section 10. T1 to T3: section 11. T4 to T6: section 12. H10 to H16, G1 to G5: section 13. K1 to K3: section 14. Rows with several assignments are sums over the lines of a section.
