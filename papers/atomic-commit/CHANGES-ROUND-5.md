# Changes after the mechanization

Text: `main.tex` at commit bce22f3e0d27e3fd13e1ccbf7b2f0941d093948b. Before: commit b97030a (the text of 2461f1f with figures). The theories in `proofs/atomic-commit/` were checked against 2461f1f; `MECHANIZED.md` lists what they found.

**Numbers.** Unchanged. Section 4.6 and Table 3 (status of the statements) are new, so the replay table is Table 4 and the model's tables are 5 to 8.

## The four repairs

| Where | Before | Now |
|---|---|---|
| Sound numbers (2.1) | q ≤ n and 2q − n ≥ f + 1 | the members are distinct, n is their number, q ≤ n and 2q − n ≥ f + 1; whoever checks counts the members |
| (V1) (7.4) | κ(e) members; numbers sound | κ(e) *distinct* members; the follower counts the members of the named roster itself and compares them with each other |
| (S2) (7.4) | "safe at that time" | "safe at that moment", and the moment is defined: the first at which a certificate of the verifier's own, timely at that moment under F's rule for the verifier, covers a block in which it uses the foreign certificate |
| "Serves" (7.4) | no remark | a paragraph: service ends with a hand-off receipt at F's threshold; with a rule above the quorum the old roster may serve for ever and the lane accepts nothing from its successors |
| Proof of Theorem 25(b) | two steps about a safe participant's own chain | each cites Proposition 22(b) for what the other participant accepts |

"Timely" now has a moment: a certificate is timely at a moment if it counts under a true entry, exists then, and the roster is safe then.

## Statements restated

| Statement | Change |
|---|---|
| Section 4, opening | "steady" (each roster safe while it serves) and "safe for the lane" (steady, true anchor, (S2)) are named separately; each theorem says which it uses |
| Theorem 3 | participants only steady. For the arbiter: its anchor in F is true and (S2) holds; it need not be steady |
| Theorem 6 | the applying participant only steady; the participants that hold their locks are safe |
| Theorem 10(iii) | steady participants; if two rosters made the statements, f + 1 members of one roster are convicted by Lemma 24 |
| Proposition 22 | three parts: (a) as before; (b) true anchor and (S2) give what steady verifiers accept; (c) steadiness gives what the instance certifies while its rosters serve |
| Lemma 24 | general: any instance X, entry A with sound numbers, rule κ, two verifiers that accepted contradictory p and q on walks from A; p leaves a record against q, and q leaves one against p or the two are separated by a height. Only the closing digests between the two statements are opened. Five kinds of pairs are listed before it, among them `Out`/`In`, the two `In`, and two locks on one version |
| Theorem 25(b) | receipts of two rosters convict as well, by Lemma 24 |
| Section 13 | the sentence that there is no lemma for the pairs of a participant is gone |

## For the theories

The paper's Theorem 3 asks less of the arbiter than `theorem_3_agreement` assumes (`safe_for F R`). Table 3 of the paper says so. To close it: restate `proposition_22b_accepted`, `no_safe_arbiter` and `theorem_3_agreement` with
`true_of R (rule F R) (anchor F R)` and `S2 F R` in place of `safe_for F R`. `walked_true` uses `safe_for` only through `S1`'s second half and `S2`.
The paper's Theorem 25(b) now also claims the conviction across rosters; `theorem_25b_safe` gives the two `of_chain` facts and `participant_pairs_across_rosters` the conviction, and no theorem joins them.
