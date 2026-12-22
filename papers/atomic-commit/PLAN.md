# Who Must Be Safe for an Atomic Step? The plan, on one page

**Problem.** Alice's deed is on one BFT instance, Bo's payment on another, and one step must change both or neither. The
instances are founded independently, so any of them may be corrupt as a whole. Somebody has to decide the outcome. Who must be
safe for the step to be atomic, what does that cost, and what is left when it fails?

**Main result, in one sentence.** If the parties name a chain of arbiter instances and check every certificate themselves, safe
participants agree as soon as one arbiter is safe, also when rosters change in mid-step; a disagreement means that at every
arbiter more than f members of one roster signed what no honest member signs; and the price, that every arbiter must
answer, is forced: s >= 2(m - l) + 1 and l > m/2 for any protocol of this kind, with every such point attained.

Why this one. It answers the title. Each later section is needed for it: receipts (what an instance can say), the chain, the
price, following an instance (without it "safe" has no meaning beyond one epoch), evidence across rosters (without it "every violation"
is false). The double sale is about two steps and the exit gives up independence from the counterparty: neither is used by the
argument, so their theorems go to Appendix B. The double sale is also the first thing a user can get wrong, so Limits states it
with its numbers.

**Running example.** Alice's deed at I_1 (31 members, quorum 21, f = 10), Bo's payment at I_2 (100, 67, 33), and R, an arbiter
of 31. Eleven corrupt members of R sign commit with ten honest ones and fail with the other ten. Used for: the problem; 21 + 21 - 31 = 11
convicted; the second arbiter; half of the arbiters going dark; R growing from 31 to 100 in mid-step; R's old roster committing and closing
over a state that says nothing.

**Formal results and status** (MC: machine-checked in Isabelle/HOL. P: proved on paper)

| # | Result | Status |
|---|---|---|
| 1 | Two receipts of one roster for contradictory statements convict 2k - n >= f + 1 members, never an honest one; also forks and double closings | MC |
| 2 | Following an instance by the rules: all that is accepted of it, and all it certifies while its rosters serve, is on one valid chain | MC |
| 3 | Agreement with one safe arbiter; with the participants as arbiters, always | MC |
| 4 | Validity with no assumption on the arbiters | MC |
| 5 | Every disagreement convicts at every arbiter, also across rosters | MC |
| 6 | Who can lose what in one lane | P |
| 7 | Termination and non-triviality when every arbiter is safe and live | P |
| 8 | The price: l > m/2 and s >= 2(m - l) + 1, and every such point is attained | P |

**Section order, as a chain of "therefore".**
1. *The problem.* One unsafe arbiter splits the step; nothing makes independent instances safe together; therefore the protocol must say
   whose safety it needs and what a failure leaves.
2. *What an instance can say.* Only certificates cross; therefore define a receipt so that two contradictory ones convict: one
   message per member after the decision, each extending the last.
3. *A chain of arbiters.* If one arbiter can split the step, ask several in sequence; therefore only the first reads a deadline, each checks all
   before it, and participants check everything. Every rule stands beside the execution that defeats the protocol without it.
4. *Why one safe arbiter is enough.* The argument uses one fact: what a safe instance is heard to say is on one valid chain.
5. *Why every arbiter must answer.* Walk along a committing run and let half of the instances go dark at each point; therefore the price.
6. *When rosters change.* The one fact was shown for one roster and a lane can outlive a roster; therefore three questions
   (whose signatures, how many, until when), each answered by the execution that defeats the easy answer; then the rules, once; then what "safe" has to mean.
7. *When two rosters certified the outcomes.* The two receipts then share no signer and the later roster may be innocent; therefore the judge opens the
   record of the step in the states that rosters closed with; therefore an inherited state must not be able to frame its heirs.
8. *What is proved.* Eight results: statement, assumptions, what each does not cover; one status table; what the models leave out.
9. *Related work.* What is new, new in this setting, known.
10. *Limits.* Only what a user must know, the double sale first.

Appendix A: every formal statement, with proof and status. Appendix B: secondary material.

**Where everything in the current draft goes.** Numbers are those of the current draft.

| Current draft | Goes to |
|---|---|
| 1 Introduction, contributions list | 1; the list is carried by the abstract, the results and the last paragraph of 9 |
| 2.1 instances, receipts, Lemmas 1, 2 | 2; full statements A.1 |
| threshold rules, sound numbers | 6, where a second roster makes them necessary; A.1 |
| 2.2 relays, 2.3 properties A1 to A5 | 2 and 1 |
| 3.1, 3.2 founding record, Table 1, six points of design | 3 |
| 3.3 what a verifier checks | 6 (it was stated twice) |
| 3.4 choice of arbiters, Table 2 | 5, after the price is known |
| 3.5 cost | B.5 |
| Theorem 3, Corollary 4, Proposition 5 | 4; A.3 |
| Theorems 6, 7, 9, 10, Proposition 8 | 4, 5; A.3 |
| edges of Theorem 10 (silence, compensation, claims, exposure) | 10 |
| Theorems 11, 12, their examples | 5 with the whole argument for the simplest case; proofs in A.6 |
| Theorem 13, Propositions 14, Theorem 15, joint holding | 10 in one paragraph; B.1 in full |
| Propositions 16 to 19 (timer, independent arbiters, pruning, old records) | 3, as the reasons for the rules; A.5 |
| "what is kept for ever", dictionaries, inherited root, planted blocks | 7, where inheritance matters; B.6 for the storage |
| 7.4, 7.5: (F3), (F4), (V1), (V2), Lemma 20, Propositions 21 to 23 | 6, rules stated once after the executions that force them; A.2 |
| 7.6, Lemma 24 | 7; A.4, with the participant's pairs that the draft lists as open |
| 8.1 exit, Theorem 25 | one sentence in 5; B.2 |
| 8.2 sealing, Proposition 26 | B.3 |
| 9 attacks: replay table, old records, lock-up | versions and last heights in 3; table and lock-up in B.4 |
| 10 the model, Tables 4 to 7 | B.7, every row kept with its label |
| 11 what an implementation needs | B.6 |
| 12 related work | 9 |
| 13 not established | "does not cover" of each result, and 10 |
| 14 conclusion | nowhere; 1 and 10 say it. Its "next step" (mechanize Lemma 2 and Theorem 3) is done |
| counterexamples | all kept: 3, 6, 7 and Tables 2 and 3 in the body; A.5, B.1, B.2; every run in B.7 |
| the four figures | message flow 3, trade-off 5, hand-offs 6, double sale B.1 |
