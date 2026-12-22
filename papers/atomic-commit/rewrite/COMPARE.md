# Old against new

`../main.tex` is the old draft, untouched. `main.tex`, `appendix-a.tex`, `appendix-b.tex` and `runs.tex` here are the rewrite, written from `PLAN.md`. Words are those of `pdftotext` on the PDF, references and tables included.

| | Old | New |
|---|---|---|
| Pages | 29 | 27: body with references 12, Appendix A 7, Appendix B 8 (4 of them tables of runs) |
| Words | 28,174 | 23,602, of which 10,302 up to page 11 |
| Abstract, words | about 150 | 143 |
| Formal statements in the body | 26 | 8 results, in one section, each as statement, assumptions and what it does not cover |
| Formal statements in all | 26 | 28 (23 in Appendix A, 5 in Appendix B), each with its status and theorem names |
| Places that state the rules for following an instance | 5 (2.1, 3.1, 3.3, 7.3, 7.4) | 1 (Section 6.4) |
| Counterexamples | in 7.1 to 7.6 and Tables 4 to 7, after the rules | beside the rule each one forces, in Tables 2 and 4, and in B.1 and B.2 |
| Rows of model runs | 95 | 95 |
| Figures | 4 | 4 |
| References | 39 | 40 |

## What the new paper is

One exchange carried through: Alice's deed (31 members), Bo's payment (100), the arbiter R (31, eleven corrupt). Certificates that convict, therefore a chain, therefore a price, and then the question on which all of it rests: what is a verifier to believe when a roster changes?
Section 6 asks it as three questions (whose signatures, how many, until when), answers each by the execution that defeats the easy answer, and only then writes down (F3), (F4), (V1), (V2). Section 7 does the same for evidence.

## What moved where

| Old | New |
|---|---|
| Rules in 2.1, 3.1, 3.3, 7.4, 7.5 | Section 6 |
| Propositions 16 to 19 | reasons in Section 3; statements A.18 to A.21 |
| Inherited roots, planted blocks (7.3) | Section 7; storage in B.6 |
| Theorems 11, 12 | the argument for two arbiters and its generalization in Section 5; proofs A.22, A.23 |
| Theorem 13, Proposition 14, Theorem 15 | first paragraph of Limits; B.1 |
| Exit (8.1) | one sentence in Section 5; B.2 |
| Seals, replay table, lock-up, cost, implementation, model | B.3 to B.7 |
| Limits, 9 paragraphs | "does not cover" of each result; 5 short paragraphs |
| Conclusion, contributions list | not kept; the abstract, the eight results and "What is new" carry them |

## Decisions for the author

- (Superseded: double spending is Section 8 and Result 9 since the language pass, see `NOTES.md` section 5.) The double sale is not a result of the body. It is the strongest warning to a user, so it opens the Limits with its numbers. If it is to stand in the body, B.1 can follow Section 7 as it is.
- The subtitle is shorter ("Atomic commit across independent Byzantine fault-tolerant instances").
- True things that found no place: `NOTES.md`, section 4.
- Figures, bibliography style and most references are read from the parent directory. `refs-extra.bib` has the one new entry.
