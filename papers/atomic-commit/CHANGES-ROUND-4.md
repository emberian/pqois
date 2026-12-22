# Rules and statements changed after READER-4

Text: `main.tex` at commit 2461f1fa75ab5b2b948483feea5d936ea5b65d7e. Before: commit 5004695. Everything below is in the paper; this file only says where to look.

**Numbers.** 1 to 23 are unchanged. Lemma 24 is new. Old Theorem 24 (exit) is 25, old Proposition 25 (sealing) is 26. Section 7.6 is new.

## Definitions

| What | Before | Now | Where |
|---|---|---|---|
| Roster | a list of members | members **and** three numbers: size n, quorum q, fault bound f. Two rosters are equal only if all of this is | 2.1 |
| Sound numbers | not there | q ≤ n and 2q − n ≥ f + 1. Asked of every anchor in F, of every hand-off (F3) and of every successor (V1) | 2.1, 3.1, 7.4 |
| Entry, anchor | (epoch, roster, closing digest) | the same with the roster's numbers inside | 3.1, 7.4 |
| Finality message | D extends H | D extends H by at least one block; otherwise the message counts for nothing | 2.1 |
| Receipt | proof that s is in chain(D) | the proof shows a position, and a position beyond the length of chain(D) proves nothing | 2.1, 3.3, 7.3, 11 |
| *Serves* | informal | the roster of a true entry serves until a hand-off receipt that counts under the entry exists | 7.4 |
| *Timely* certificate | not there | counts under a true entry and existed at some time when that roster was safe | 7.4 |
| *Steady* | not there | the roster of every true entry is safe as long as it serves, including the moment the first hand-off receipt exists | 7.4 |
| *Safe for a lane* | "the hypothesis of Proposition 22 holds" | (S1) steady, and F's anchor true; (S2) the roster of a true entry, from the anchor's epoch on, is safe whenever a steady verifier of the lane records a successor under the entry or accepts a statement on a certificate under it, in this lane or another with the same rule | 7.4, used in 4 |

A *true* entry is defined as before: the first epoch's; then the successor given by a hand-off receipt that counts under a true entry and existed at some time when its roster was safe.

## Rules

- **(F1)** adds: D commits to the state that results from executing the blocks.
- **(F3)** adds: the hand-off names a roster with sound numbers. It names the epoch e + 1.
- **(F2), (F4)** unchanged.
- **(V1)** A certificate counts under an entry *and a rule* if it is for the entry's epoch, by κ(e) members of its roster, carries its closing digest, and is for a digest that adds a block to that one. κ(e) is computed from the numbers in the entry. A successor is recorded only if the hand-off names epoch e + 1 and sound numbers. It is kept per entry and rule. The first stays.
- **(V2)** unchanged.
- **`Apply` on a locked object** (Table 1, second row): the object must also be at version v_j.
- **`Exit`**: the frozen lock must be on x_j at version v_j.
- **The entry of a consumed version**: an application writes its lane over whatever is there.
- **`Freeze`** by a participant that neither locked nor applied: the refusal is always recorded, also if another operation is recorded for version v_j.

## Statements

| Statement | Change |
|---|---|
| Lemma 2 | none; "at least f + 1" now rests on sound numbers |
| Theorem 3, 6, 7, Corollary 4 | text unchanged; "safe" has the new meaning |
| Theorem 10(iii) | "of one roster, of an epoch e"; the count f + 1 follows from the check in (V1) |
| Theorem 13(b) | the locks are made "by one roster of I in one epoch" |
| Lemma 20 | wider: two certificates of one roster in one epoch convict if neither digest extends the other, or if one properly extends the other's closing digest. Two different closing digests are the special case |
| Proposition 22 | now (a) for *every* instance and rule: at most one true entry per epoch, and all timely digests on one valid chain; (b) for an instance safe for a lane: that chain holds everything it certifies while its rosters serve and everything steady verifiers accept in the lane. New proof |
| Proposition 23 | new part (c): entries without the numbers break agreement with one Byzantine member per arbiter |
| Lemma 24 | new, with no reader yet: when two rosters of an arbiter certified the two outcomes, closing digests and the record of T under them convict 2κ − n members of one roster, if the paths for the record exist |

## Suggested core for a mechanization

Lemma 20, Proposition 22(a), Proposition 22(b), then Theorem 3 from 22(b). Rosters, thresholds and (F1) to (F4), (V1), (V2) are all they use. For Theorem 3, "applies" means that the application is on the chain of 22(a).
Lemma 24 needs in addition that a state digest determines the record of T, and that no rule changes a record once written.
