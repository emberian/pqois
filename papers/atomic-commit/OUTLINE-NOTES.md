# Atomic commit paper: claims, evidence, pending

Draft v0.1.0 of "Who Must Be Safe for an Atomic Step?" (`main.tex`, `refs.bib`, `main.pdf`), written 22 December 2026 from
`docs/design/atomic-commit.md`. This file maps every claim in the draft to its evidence and lists what is pending. It is
a working note, not part of the paper.

Roots: `M/` = `docs/design/scripts/atomic-commit/` in this repository (`model.py`, `roster.py`, `signers.py`, `run.py`,
`run.out`). `D` = `docs/design/atomic-commit.md`. "paperbin" = the local paper library; "mirror" = the local IACR ePrint
mirror.

Tags: **PAPER** proved on paper in the draft, by me, read by nobody else. **RAN n** section n of `M/run.out`.
**READ-ME** I read the cited part of the primary source for this draft. **ABSTRACT** only the abstract was read.
**READ-LANE** a sibling design file read it and I rely on that. **ARGUED** reasoning without a proof.

## Pending before deposit

1. **Referee pass on the proofs.** No reader has checked any proof. The ones most worth attacking, in order:
   - Theorem 11 (liveness trade-off). New proof in this draft, by a chain of executions along one committing run.
     The design file's three-world sketch was wrong for active participants (a participant in the "commit world" may
     need later statements of the other participant, which it does not give in the split world). Points to check:
     the delivery model (a dead instance's undelivered statements are lost; each delivery is scheduled separately);
     that property V has to say "is engaged already", not "at some time"; that `c^a_j` depends only on the side's
     histories; the case of the event at an instance of Q.
   - Proposition 19 (the fence): the induction across epochs, and rule (F4) for joiners.
   - Theorem 20 (exit), part (a) for k >= 3 and part (d).
   - Lemma 2 and the list of contradictory pairs in Section 3.2.
2. **Reading gaps that remain.**
   - Guerraoui 1995: abstract only, from the publisher's page. The repository copy is behind a captcha and the web
     archive was offline. The paper cites it for the two statements in its abstract (impossibility with strong
     validity under unreliable failure detectors; the weak form reduces to consensus).
   - Guerraoui-Wang 2017: abstract, Section 1 and Section 2 (definitions) read; no proofs. Cited only for the weak
     form of validity and for what the paper measures.
   - Skeen 1981: abstract, assumptions, the fundamental nonblocking theorem, its corollary and the lemma read; the
     termination protocols (its Sections 5 and 6) not.
   - Tas-Tse-Wang: Sections 1 to 6.1 and Appendices F.1 and F.4 read. F.2 (triangular composition) and F.3 (general
     circuits) not. "They build overlay ledgers for every point" rests on their Theorem 1 and its proof in 5.2.
   - XCLAIM: Section IV-B/C and the model paragraph with the exchange-rate oracle read; Section V by search only.
   - IBC: ICS-7 (state, validity predicate, misbehaviour), ICS-4 (timeouts), ICS-2 (definitions) read. ICS-20 not
     read. The sentence "a transfer commits when the destination chain receives the packet" summarises ICS-4's packet
     flow and was not checked against the transfer application.
   - Sheng et al. (forensics), Alpos et al., Al-Bataineh, Shapiro, Lewis-Pye-Shapiro, Chung-Liu-Zhang, Xue-Herlihy,
     Herlihy 2018: abstracts only. Each is cited for what its abstract says.
   - Civit et al.: the opening of Section 4 (the ratifier) read. Orcaella: one sentence on the post-vote rule checked
     in the local copy; the rest READ-LANE via `docs/design/core-v3.md`. The clause "including one whose own
     messages are not signed" in Section 11 is my inference from "closed-box", not a statement of either paper.
3. **References not checked against a primary copy.**
   - FIPS 204: no local copy. The 3,309-byte ML-DSA-65 signature is taken from sibling papers and
     `docs/design/aggregation.md`.
   - Dwork-Lynch-Stockmeyer 1988: metadata from the reference list of Gray-Lamport. Not opened.
   - Gray-Lamport: the arXiv version was read; the journal details are from Guerraoui-Wang's reference list.
   - Dovetail: local preprint; no ePrint number found in it, cited as "Preprint, 2026".
   - IBC: cited by repository URL with an access date; the files were fetched on 22 December 2026.
   - `arlynx2026when` is an undeposited sibling preprint.
4. **Evidence gaps the paper states and does not close** (Section 13): evidence across epochs; evidence for a forked
   history; no theorem for unsafe arbiters that keep answering.
5. **Differences between the paper's protocol and the model.** None changes a result I know of; each is a place
   where the model's agreement with a theorem is weaker than it reads.
   - The model has no heights. A lane's deadline is one event. The committed set and "fail as an absence" are not
     modelled, only the pruning variant.
   - Lock receipts are in a global pool. In the paper the commit statement carries them. Availability is therefore
     not modelled.
   - Thresholds, epochs and anchors are absent from `model.py`. `roster.py` has epochs for one participant and the
     arbiter, one hand-off each, and builds the hypothesis of Proposition 19 into the rules "fence" and "window".
   - Exit: the model's "frozen" and "left" certificates carry neither the outcome nor the set Omega; a refusal is the
     same certificate as a freeze; every live locked participant owes a freeze. So the A3 results for the exit assume
     that everyone freezes.
   - Joint holding (rows D4 to D6): the model's second instance co-signs locks and outcomes in order, but other
     instances ask for its co-signature only on locks. Theorem 14 asks for both receipts on every statement.
   - Unsafe participants have no state in the model, and effects are not modelled.
   - Rows E3 and part of E4 use the thin sweep (every unsafe set with nobody dead, every dead set with nobody
     unsafe). The paper says so.
   - The participant's optional refusal of a far deadline is not modelled.
6. **Dropped from the design file and not in the paper:** early fail on a certified refusal or a withdrawal; the
   label that binds a sealed payload to its lane; the per-receipt byte table from `aggregation.md`.
7. **Corrections owed to sibling files.** `D` is corrected in place (termination for safe arbiters; co-signed locks
   are not enough; Theorem 6 superseded). Not yet edited: `open-problems.md` A.1 (A1 over safe participants; A5 per
   lane) and A.4 item 5 (lock endorsement must be joint holding); `aggregation.md` 5.4 and `architecture-v2.md` 2.4
   step 4 (participants check lock receipts); `core-v3.md` 1.6 item 1 (Lemma 2 covers one-chain contradiction).
8. **Companion archive.** To assemble: `M/` with `run.out`. The reproducibility paragraph names only these. If the
   referee pass produces reports, add them and the phrase "and the internal review reports" as in the sibling papers.
9. **Run record, for the archive README and not the paper.** `python3 run.py` took between two and nine minutes on a
   laptop (Python 3.15), depending on load; the largest sweep is k = m = 3 with 4,096 assignments and 1,584,064
   states. `run.py` exits non-zero if any result differs from its prediction.
10. **Machine-checking.** Nothing is. The paper names Lemma 2 and Theorem 3 as the first targets.

## Claims and evidence

| Claim (paper) | Evidence |
|---|---|
| Lemma 1 (one chain), Lemma 2 (contradiction convicts) | PAPER. Lemma 2 enumerated for n = 4, 6, 7: RAN 9 (`signers.py`) |
| Remark: f + 1 signatures give no evidence; one restored member is convicted | RAN 9, last two lines. Herlihy-Liskov-Shrira's f + 1: READ-ME, their Section 6.5 |
| Theorem 3 (agreement) | PAPER. RAN 1 (row B): A1 fails exactly when every arbiter is unsafe |
| Corollary 4 (participants as arbiters) | PAPER. RAN 1, lines "arbiters = first participants" (row O) |
| Proposition 5 | PAPER. RAN 4a |
| Theorem 6 (validity) | PAPER. RAN 1 (A2 never fails); without the check: RAN 5f (row V1) |
| Theorem 7 (termination) | PAPER. The model has no time; RAN 1 gives "A3 fails iff an arbiter is dead" |
| Remark on unsafe arbiters that answer | ARGUED, and RAN 1 (unsafe live arbiters owe one answer with a valid prefix) |
| Proposition 8 | PAPER (one line). RAN 4b |
| Theorem 9 (non-triviality) | PAPER. RAN 2 (row N) |
| Theorem 10 (containment) | PAPER. Part (iii): RAN 1 (every A1 state has a pair for every arbiter; no safe instance has one). Parts (i), (ii): not modelled |
| Theorem 11 (liveness trade-off) | PAPER only. Adapts Tas-Tse-Wang Theorems 2 and 11 (READ-ME) |
| Theorem 12 (one object, N steps) | PAPER. N = 2: RAN 4c (row D1) |
| Proposition 13 (shared first arbiter) | PAPER. RAN 4f, 4g (row D7) |
| Co-signed locks are not enough | RAN 4d, 4e (same version), RAN 4i (row D3: resale on the next version, no contradictory pair) |
| Theorem 14 (joint holding) | PAPER. RAN 4j, 4k, 4l, 4m (rows D4 to D6), with the difference in item 5 above |
| Proposition 15 (local timeouts) | PAPER. RAN 5a (row L1) |
| Proposition 16 (independent arbiters) | PAPER. RAN 5b, 5c, 5d (rows I1 to I3) |
| Checking only the last arbiter | RAN 5e (row C1) |
| Proposition 17 (pruning) | PAPER. RAN 5g (row P1) |
| Proposition 18 (a retired roster) | PAPER. RAN 8, rules "none" and "track" (rows H1, H2) |
| Proposition 19 (the fence) | PAPER. RAN 8, rules "fence" and "window" (rows H3, H4) |
| IBC's trusting period is the window rule | READ-ME: ICS-7 `initialise` and `verifyHeader` |
| Theorem 20 (exit) | PAPER. RAN 3 (rows E1, E3), 3a (E2), 3b (E0), 3c |
| Fallback arbiter | RAN 3, lines "X" (row E4). No proof |
| Proposition 21 (sealing) | PAPER, given the release rule. RAN 7a to 7f (rows S1 to S6) |
| Table 3 (replays) | Byzcuit Sections 3 to 6: READ-ME. Rows 1 and 4 run with the rule removed: RAN 6a, 6c; with it: 6b. Rows 2 and 3: ARGUED |
| Cost figures | Arithmetic: 21 x 3,309 B and 67 x 3,309 B. Dovetail's 114 kB for 32,768 signatures: READ-ME, its abstract |
| Tendermint precommit quorums are not sufficient evidence | READ-ME: the Tendermint survey, its Sections 2.6.3 and the open-problem paragraph on amnesia |
| Related work | per item 2 above |

## Table 4 rows and where they are in `run.out`

B, O: section 1. N: section 2. E1, E3, E4: section 3 summary lines; E2: 3a; E0: 3b. D1: 4c; D2: 4d; D7: 4f (and 4g);
D3: 4i; D4: 4j; D5: 4k; D6: 4l. L1: 5a; I1 to I3: 5b to 5d; C1: 5e; V1: 5f; P1: 5g. Y1 to Y3: 6a to 6c. S1 to S6: 7a
to 7f. H1 to H4: section 8. The signer enumeration: section 9.

Totals in the table are sums over the lines of a section: row B 64 + 256 + 1,024 + 256 + 1,024 + 4,096 assignments and
2,104 + 20,048 + 195,552 + 18,800 + 168,352 + 1,584,064 states; row O 16 + 16 + 64 + 64 + 64 and 476 + 1,148 + 4,216 +
9,576 + 22,968; row E1 64 + 256 and 16,752 + 407,520; row E3 31 + 63 and 12,982 + 145,020; row E4 256 + 63 and
173,072 + 142,438.

## What changed from the design file

- Termination is stated for safe and live arbiters.
- The lower bound has a new statement (properties NT, V, AG, IT) and a new proof.
- The double-lock result is a theorem about lane-local protocols, and its remedy is joint holding. The design file's
  "one co-signature per version" is shown insufficient.
- The fence is a proposition with a proof; the window is related to IBC's trusting period.
- The model gained: k = m = 3; the participants as arbiters; the exit with two arbiters; `roster.py` (replacing
  `epochs.py`) with a roster change of a participant or the arbiter at any point of the lane and four rules; the
  resale configurations with a co-signer that follows the object.
