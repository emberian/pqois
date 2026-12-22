# Referee report: "Who Must Be Safe for an Atomic Step?" (draft v0.1.0)

This report is about the first draft, commit dec3966. `OUTLINE-NOTES.md` maps its statement numbers to the current ones.

22 December 2026. Read: `main.tex` at dec3966, then the design file, the notes and the model. Line numbers are lines of
`main.tex`. Statement numbers are those of the PDF (one counter for all statements).

## Summary

The core is right: Lemmas 1 and 2, agreement (3), validity (6), the liveness trade-off (11) and the exit (20). No
central theorem is wrong. Two propositions are false as written for chains of two or more arbiters (17, 18a), and one
is contradicted by the paper's own exit (15). One headline claim, "any number of steps", needs a stronger hypothesis than "unsafe" (12). The
fence (19) has a hole for members who join late. The protocol text has gaps, two of which break agreement or
termination if implemented as written. The trade-off is the bound N > 2F + M that Lamport stated in 2002, in a new setting, and must be
presented that way.

Must fix before deposit, in order:

1. Theorem 12 and the abstract: an unsafe instance with b < κ cannot serve N victims for every N.
2. Propositions 15, 17 and 18(a): the statements.
3. Proposition 19: the hypothesis must cover every later joiner, not only the roster of e + 1.
4. Specification: participants must remember settled lanes (Section 11 lists a state that forgets them), and receipts
   embedded in statements must be refreshable across epochs.
5. The abstract's evidence claim (one roster) and the omitted prior work for Theorem 11.

## Verdict per statement

| Statement | Verdict |
|---|---|
| Lemma 1, one chain | Correct |
| Lemma 2, contradiction convicts | Correct. The list of contradictory pairs (l. 327) needs two repairs |
| Theorem 3, agreement | Correct, within one epoch or under the hypothesis of 19 |
| Corollary 4, participants as arbiters | Correct with a repair (two thresholds for one instance) |
| Proposition 5, all arbiters unsafe | Correct |
| Theorem 6, validity | Correct |
| Theorem 7, termination | Correct with a repair (a participant that locks late) |
| Proposition 8, dead arbiter | Correct, without the exit |
| Theorem 9, non-triviality | Correct; add the relay to the hypotheses |
| Theorem 10, containment | (i) correct. (ii) correct with a repair. (iii) correct as stated; the abstract and A5 say more than it does |
| Theorem 11, liveness trade-off | Correct. Tight. The bound is known for consensus |
| Theorem 12, one object, N steps | Correct in the model of Section 5; wrong for the instances of Section 2 when b < κ. Repair below |
| Proposition 13, shared first arbiter | Correct, and weaker as a remedy than the text suggests |
| Theorem 14, joint holding | Correct with a repair (what fixes the pair). Does not compose with the exit |
| Proposition 15, local timeouts | Wrong as stated; correct for conditions on the instance's own state and time |
| Proposition 16, independent arbiters | Correct |
| Proposition 17, pruning | Wrong as stated for m ≥ 2; correct for m = 1 |
| Proposition 18, a retired roster | (a) wrong as stated for m ≥ 2, correct for m = 1; (b) correct |
| Proposition 19, the fence | Gap in the hypothesis; correct with the repair below |
| Theorem 20, exit | Correct, all four parts, given the relay. (b) can be strengthened. Its costs are understated |
| Proposition 21, sealing | Correct given the release rule; (b) needs an own statement to release on |

## Statements in detail

### Lemmas 1 and 2

Both proofs hold. For Lemma 2: if both receipts are under one digest, every signer is Byzantine, and the proof covers
it. An honest member with a durable record cannot be convicted **provided** the two statements really exclude each
other on every valid chain. So everything rests on the list at l. 327. I checked each pair against Table 1. Commit/Fail,
the two endorsements and the two locks are right. Two repairs:

- **In against Applied-by-exit.** `In(T,o)` is defined as "the statement Applied(T,o)" that Apply emits (l. 889), and
  Exit emits a statement with the same name (l. 893). A participant that froze and left honestly has certified
  `Out(T)` and `Applied(T,o)`. A judge who reads the second as `In` convicts honest members. Give Exit its own
  statement, say `Exited(T,o)`.
- **Hand-offs.** Two hand-off statements of one epoch that name different rosters exclude each other and are not
  listed. They matter: an unsafe roster can hand off to two rosters, and then two receipts "of epoch e + 1" are not
  from one roster. "One epoch" in Lemma 2, 10(iii) and 20(b) must read "one roster". With the pair listed, the
  forked hand-off convicts the roster at which the two histories part.

**Does a violation always give two certificates of one roster? No.** It does within one roster. If commit was
accepted under epoch e and fail under e' > e, it does not, as Section 13 admits. The abstract ("A violation of
agreement convicts at least f+1 members of every arbiter, from two certificates of one roster and nothing else") and
A5 ("every violation of A1 leaves evidence") omit the condition. Add it in both.

### Theorem 3 and Corollary 4

Theorem 3 is correct. "In every execution" is per epoch, or under Proposition 19; say so in the statement.

Corollary 4: a participant that is also an arbiter can have two thresholds in F, κ as participant and κ' as arbiter.
"Safe participant" gives b ≤ 2κ − n − 1. If κ' < κ, the same instance can be unsafe as an arbiter, and Theorem 3 does
not apply. Repair: F gives one threshold per instance, or requires the arbiter threshold to be at least the
participant threshold.

### Theorem 7

The count (m+1)D + mδ is right. `Lock` has no deadline guard, so a participant can lock after t, and then it does not
apply by the stated time. Repair: t is the latest of the stabilization time, R1's certified height d, and the time that
participant's lock is ordered. The remark on unsafe arbiters that keep answering (l. 481) is correct.

With the exit added, the theorem no longer holds as stated; see Theorem 20.

### Theorem 10

(i) Correct; close to its own definition. A safe but dead receiving instance also leaves an owner with nothing, and
`short` does not count it. (ii) "gives it up only by applying commit" needs the rule that the effect of fail leaves the
owner unchanged. Section 2.3 lets the lane fix any effect for each outcome. Add the rule to the founding record.
(iii) Correct, with "one roster" as above.

### Theorem 11 (the riskiest one)

**The proof is correct.** I checked each step:

- `c^a_j` depends only on the histories of side a, because a dead instance's undelivered statements are lost.
- Claim 1: V gives that P1 is engaged after E_j already, because side 1 has not moved. `W^2_j` alone, with every
  instance safe, already gives this. IT gives an outcome in `W^1_j`; AG in the split execution makes it commit. The
  converse uses V for P2 and is symmetric.
- Claim 2: `c^2_0 = 0` needs the sentence that a participant whose owner asks nothing is never engaged. It is there.
- The step: for an event at Q, the second copy starts one event later. That event's input is an owner's request or a
  statement certified within E_j, so it is available, and only an unsafe instance is duplicated.
- The case l ≤ m/2 has Q empty and is a contradiction for every s.

Repairs and remarks:

- **Clocks.** Events consume only requests and statements. The paper's own R1 reads a height that grows without input,
  so the protocol is not literally in the model. Add a tick input, delivered by the scheduler. The proof is unchanged.
- State that A contains no participant. The proof uses it, and Corollary 4 is outside.
- **Delivery model.** Losing a dead instance's certified statements is a strong assumption, since certificates are
  transferable. The theorem does not depend on it. If statements certified in E_j are always delivered, compare side 1
  after E_{j+1} with side 2 after E_j, or the reverse, for an event at *any* instance: `c_j = 0`, `c_{j+1} = 1` and
  Claim 1 give different outcomes directly. That variant also removes the case split.
- The abstract says every arbiter must be live "and this cannot be avoided". That is the case s = 1 only.

**Tight: yes, at every point.** The paper claims only s = 1, l = m. In general, let the arbiters run single-shot
Byzantine agreement among themselves (prepare, commit, view change) with quorums of l:

- With at most m − s ≤ 2l − m − 1 unsafe arbiters, two quorums share at least 2l − m > m − s members, so a safe one.
  Hence one prepared outcome per view, and a view change carries a final outcome forward.
- With all arbiters safe and l live, a quorum answers after stabilization.
- A commit proposal carries Λ and participants check Λ, which gives V. A fail proposal needs no participant, which
  gives IT.

This is a sketch and uses tick inputs. Theorem 1 of Tas, Tse and Wang gives the same points for ledgers.

**Relation to known bounds.** Put F = m − l (arbiters that may be silent) and M = m − s (arbiters that may lie). Then
s ≥ 2(m−l)+1 is exactly **m > 2F + M**.

- Lamport, *Lower Bounds for Asynchronous Consensus* (note of 30 September 2002; the 2006 journal version covers
  non-Byzantine failures only),
  Approximate Theorem 1: N > 2F + M, with M the failures under which safety holds and F those under which liveness
  holds, set independently. I read the 2002 note. It calls the results approximate and defers precise proofs.
- UpRight (Clement et al., SOSP 2009) uses 2u + r + 1 nodes to order requests, with u failures for liveness and r
  commission failures for safety. The same count. I read its Section 2 and the node counts.
- Flexible BFT (Malkhi, Nayak, Ren, arXiv 1904.10067): faults below q_c + q_r − 1 for safety and at most 1 − q_c for
  liveness. The same trade-off with quorum fractions.
- Tas, Tse and Wang, Theorems 2 and 11: the same inequality for overlay ledgers. The citation is accurate. Their proof
  compares three worlds; this one follows an event chain, and that difference is real.

What is new is the setting: active participants, "engaged" in place of a proposal, and commit validity. It is not a
corollary of the consensus bound as cited, since the participants are inputs and learners at once. State it as "the
N > 2F + M trade-off holds for commit with independent termination", citing Lamport first.

Classical commit fits too: for m = 1 it gives l = 1, the blocking of two-phase commit, and for s = m it gives l > m/2,
the majority of coordinators in Paxos Commit.

### Theorem 12 and the abstract

In the model of Section 5, where an unsafe instance may certify anything, the proof is correct. (Strictly, the paper's
protocol is not lane-local at I itself, whose lock guard reads other lanes. Require it only of instances other than I.)

Section 2 calls an instance unsafe from b = 2κ − n, and says it "may hold receipts for any statements". With b < κ it
cannot: every certificate then has an honest signer, who signs only valid chains, and all it signs lies on one chain. N
pairwise contradictory receipts need N disjoint groups of κ − b honest members:

> For 2κ − n ≤ b < κ, a roster can issue at most ⌊(n − b)/(κ − b)⌋ pairwise contradictory receipts, and hence can sell
> one object on one version to at most that many lanes.

At n = 3f + 1, κ = 2f + 1, b = f + 1 this is **two**. For the paper's roster of 31 it is two at eleven corrupt members,
three at sixteen, and unbounded only from twenty-one. `forks.py` confirms the formula by enumeration for five roster
shapes. The bound also limits resales on later versions while the arbiters are safe: every valid chain contains at most
one of the sales.

Repair: "a participant with b ≥ κ commits one object in N steps for every N; with 2κ − n ≤ b < κ in at most
⌊(n − b)/(κ − b)⌋", a number that is at least two for every unsafe b. Correct the abstract, contribution (iv) and l. 184. This also strengthens the paper: a higher κ buys a bound on victims.

The same care applies to row D3 as told at l. 714 ("as if T had failed"). With a safe arbiter no fail certificate
exists, so honest members do not sign that chain, and the story needs b ≥ κ. For smaller b, let the other fork use the
object in some other operation, which also raises the version. The conclusion stands.

### Proposition 13

Correct. The rule keys on (I, x, v), so the resale on version v + 1 defeats it even with one safe first arbiter for
both lanes. My model shows this with I alone unsafe. Row D7 tests only the same version. Say so next to the
proposition; it is the same failure as that of the lock co-signer.

### Theorem 14 (the corrected remedy)

The proof is correct. I re-ran the paper's attack and its variants with **both** receipts required on every statement,
which the author's model does not do. Over every unsafe subset of {I, E, R1, R2}, on version v and on v + 1, the object is sold
twice only if I and E are both unsafe, or the first lane's arbiter is, in which case A1 has failed in that lane. The claim holds.

Three conditions to add:

- **The pair must be fixed by the object.** If the record F names the holder, an unsafe I shows (I, E) in one lane and
  (I, E') or I alone in the next. The text says this for the co-signer (l. 712) and not in the theorem. Require that
  the object's identifier commits to both holders and that verifiers refuse any other pair.
- **It does not compose with the exit.** With everything safe and live, I orders a freeze and E orders the application.
  The pair has then certified `Out` at one half and `In` at the other, and neither counts. The other participant,
  if frozen, waits for ever, and the two halves apply different outcomes. My model finds this. The paper claims
  only Section 4 for the pair, so nothing is false, but it should exclude Section 8.1 explicitly.
- The two halves order requests independently. If the owner signs two lanes, I may lock one and E the other; neither
  lock counts and both lanes fail. If only I locked before the deadline, E must lock late and apply the fail, or the
  versions stay apart. Mention both.

### Proposition 15

As stated it covers any local condition "that does not involve a final certificate". The exit is such a rule: it
applies fail on `Out` statements, with no final certificate, and Theorem 20 proves it safe. Repair: "a condition on the
participant's own state and time, which can come to hold whatever the other instances have certified". The proof is
then correct.

### Propositions 17 and 18(a)

Both proofs treat one arbiter, and the statements do not say so. With m ≥ 2 and a second safe arbiter that keeps its
record, R1's later fail is never endorsed, and Theorem 3 gives agreement. My model: R1 prunes, everything safe, m = 1
gives A1 and convicted honest members; m = 2 gives only the convicted honest members. Repairs: 17, "let R1 be the only
arbiter"; for any m the conviction of honest members remains. 18(a), "if the retired rosters of all arbiters are
corrupted". The corruption needed there is κ of the retired roster if every honest member signed the hand-off, since
(F2) then stops the others.

The paper gives pruning advice for R1 only. A later arbiter has no height at which its record becomes final. It may
drop old lanes only if it then refuses them, for example by the deadline d in F.

### Proposition 19 (the fence)

The induction is sound: I checked the late verifier, the closing digest and the acceptance times. The hypothesis is too
weak. It protects roster e while a member of the roster of **e + 1** has e as its newest epoch. A member of roster 3
that starts from an anchor at epoch 1 is not covered.

*Execution.* All verifiers and all of roster 2 have recorded epoch 2. Roster 1 is then corrupted, which the hypothesis
allows. The honest members of roster 3 join from an anchor at epoch 1. Roster 1 shows them a hand-off to a false roster
2', which hands off to roster 3 with a false closing digest. They sign extensions of it, as (F4) tells them to.
Verifiers that recorded the true hand-off to epoch 3 accept those certificates. No roster had more than its allowed
Byzantine members at any time the hypothesis names, and the accepted digests lie on two chains.

*Repair.* "... or some honest member of the roster of **any later epoch**, has e as its newest recorded epoch". The
proof then holds as written. "Some verifier" may also be weakened to "some safe verifier", which matters because an
unsafe or dead one would otherwise extend the duty for ever.

### Theorem 20 (exit)

(a) to (d) are correct. In (d) the proof uses the relay and stabilization; put them in the statement. My model agrees
for k ≤ 3, m ≤ 2 on every unsafe set, with freezing left voluntary.

(b) can be strengthened: *in every violation of agreement, with no assumption on the arbiters, either every arbiter
or some participant has certified two contradictory statements.* Proof: if both outcomes rest on final certificates,
use 10(iii). Otherwise one safe participant left on `Out` statements only, and the paper's argument that finds p'' did not
use the safe arbiter. The model agrees in every A1 state.

Costs the paper does not state:

- One unsafe participant can force the exit. It certifies `Out(T)`, anyone shows it, and every participant that has not
  applied freezes. From then on a dead third participant blocks the lane although all arbiters are live. This removes
  Theorem 7's "the other participants may be unsafe or dead".
- An owner can freeze after the arbiters have committed and before the applications are ordered, and turn a commit
  into a fail. Theorem 9 needs "nobody freezes" once the exit is allowed.

### Proposition 21

Correct as a consequence of the assumed rule. In (b) an arbiter "releases when it holds a final certificate", but
release is defined on a statement of its own. Add such a statement.

## The specification

What an instance records and certifies is mostly clear. These points are open or wrong:

1. **Participants must remember settled lanes.** Freeze tests "has not locked for T" (l. 888). Section 11 lists the lock
   table as version, lock, frozen flag and refused lanes (l. 1140). After an application that state no longer shows that T
   was applied. A later Freeze(T) then yields `Out(T)` after `In(T, commit)`: the others leave with fail and honest
   members are convicted, all instances safe. My model with that state finds exactly this. It is Proposition 17 for participants. Keep,
   per object, the lanes that were applied.
2. **Embedded receipts go stale.** Commit(T) contains Λ, Φ is checked with Λ, and the fence accepts a receipt only under
   the newest recorded epoch. If a participant's roster changes after the commit, a verifier that recorded the change
   must reject Λ, and the lane blocks with everything safe and live. Say that a statement may be re-proved under a later digest,
   and that a verifier accepts fresh receipts for the statements in Λ, Ψ, Φ and Ω in place of the embedded ones.
   `roster.py` assumes this silently ("certifies its lock again").
3. **An old signed record stays usable.** Lock has no deadline and anyone may submit it. If I_j never locked, F can be
   submitted long after the deadline. If the arbiter has dropped the set and refuses Fail (l. 813), the object is
   locked for ever. Add a last height of I_j's own chain for *acquiring* the lock. This does not conflict with Proposition 15.
4. Require distinct instances within the arbiter chain, and either distinct participants or the object in
   `Applied`, `Out` and `In`, which now carry only T.
5. The fail effect and the two thresholds, as above.
6. Which anchor counts when a verifier already has a newer epoch than F's anchor: its own record. Say so.

## The counterexamples, replayed by hand

| Rule removed | Result |
|---|---|
| Lock with a local timeout (L1) | Goes through; no contradictory pair |
| Independent arbiters (I1, I2, I3) | All go through |
| Only the last arbiter checked (C1), locks not checked (V1) | Go through |
| Pruning (P1) | Goes through for m = 1 only |
| Retired roster (H1, H2) | Goes through for one arbiter. H2 also shows A3: a verifier that recorded the hand-off no longer accepts the forged lock the arbiter used. The paper does not explain that entry |
| Co-signed locks (D3) | Goes through, with the caveat on b above |

## The model

`python3 -I run.py` fails with `No module named 'roster'`, because `-I` drops the script's directory. I ran an unmodified copy with `-I`
and that one directory added. 95 seconds, exit 0, output **byte-identical** to `run.out`. The totals in Table 4 match it.

The code does what the paper says, and the dead set affects only owed steps, so the thin sweep is sound for A1 and A2.
The differences in the notes are real. The ones that hid something:

- P1 and H1 run with m = 1, which hid the wrong quantifier in 17 and 18(a).
- Unsafe instances say anything, which hides the bound in Theorem 12.
- Every participant keeps its full history, which hides gap 1.
- Joint holding was tested on locks only, and never with the exit.
- `roster.py` has one hand-off per instance, so the joiner of a third epoch cannot appear.

### Independent checks (my code, appended)

**`commit.py`**: a second model written from the paper. R1 has heights, both holders must certify every statement about a
joint object, participants' memory is explicit, and freezing is voluntary.

| Check | Result |
|---|---|
| Chain, k ≤ 3, m ≤ 2, every unsafe and dead set | 0 mismatches with Theorems 3, 6, 7, 10(iii). State counts equal the author's |
| Exit, k ≤ 3, m ≤ 2, every unsafe set | A1 exactly as in Theorem 20; evidence in every A1 state; no honest instance convicted |
| Exit, every dead set | A3 also when only arbiters are dead and nobody freezes, as "one of them freezes" in 20(d) implies |
| Exit with the lock table of Section 11 | A1 and honest members convicted, all safe |
| R1 prunes | m = 1: A1 and honest convicted. m = 2: honest convicted only |
| Joint holding, versions v and v + 1 | Sold twice only if I and E are unsafe, or the first arbiter is |
| Joint holding with the exit | Fails with everything safe and live |
| Shared first arbiter with the index rule, version v + 1 | Sold twice with I alone unsafe |

**`lower.py`**: runs the proof of Theorem 11 as an algorithm. For a given protocol it finds a committing run, builds
every W and every split execution, simulates them, and looks for a concrete violation of V, IT or AG. Over 42,000
random protocols, nine pairs (m, l) with m ≤ 5, 40,880 of which had a committing run: **none escaped**. The chain and all quorum
rules fail where the theorem says. This tests the argument, not all protocols.

**`forks.py`**: the bound on contradictory certificates, five roster shapes, all b.

## Related work

- **Theorem 11**: cite Lamport, UpRight and Flexible BFT, as above. I found no earlier statement of the bound for atomic commit.
- **"All four assume every shard safe" (l. 1167), and l. 97.** Not accurate for Chainspace. It has a second threat model
  with dishonest shards, claims non-repudiation there ("evidence exists to pinpoint the parties or shards"), and
  proves an auditability theorem. S-BAC's own guarantees do assume honest shards. The audit is a full re-execution by an
  auditor; "from its records" undersells it. This is the closest prior work to the paper's third question.
- **Missing line: Byzantine commit.** "In all of these the processes crash and do not lie" is true of the papers cited, but
  the ones that treat lying are absent. Zhao (arXiv cs/0612083, 2007) replicates the coordinator with Byzantine
  agreement and has it justify commit by a *decision certificate* of the participants' signed votes, which is Λ in another setting. It
  cites Mohan et al. and Rothermel et al. for earlier versions.
- Also worth citing: van Glabbeek et al. (arXiv 1912.04513), cross-chain payment with an impossibility without
  synchrony and an eventually terminating protocol; Penzkofer and Cassez, CATs (arXiv 2607.05387), one BFT coordination layer
  assumed safe. I read the abstract of the first and parts of the second.
- Accurate as far as I checked them in the sources: Byzcuit (attacks, two causes, cached sequence number, dummy objects), Atomix as client-driven, Gray
  and Lamport's four properties, Herlihy, Liskov and Shrira (f + 1 signatures, a decisive point), Zakhary et al. (Lemma 5.1
  assumes no fork), and Tas, Tse and Wang (Theorems 1, 2, 11, accountability).
- SpiralShard: I confirmed sequential endorsement of corrupted shards from the abstract. I did not verify the two-thirds
  figure or its use of two-phase commit.
- Not checked: the three-phase commit sentence, XCLAIM, IBC, Casper, forensics, Civit et al., Orcaella and the other papers the notes list as
  abstract-only.

Search: `paperbin` by name and full text; the web for the trade-off and for Byzantine cross-chain commit. The ePrint
mirror has no title index I could search, so I did not cover it.

## What may be stated as a theorem

**As written:** 1, 2, 3, 5, 6, 8, 10(i), 10(iii), 11, 13, 16, 18(b), 20, and 9 with the relay named. Theorem 11 with its
attribution, a tick input, and arbiters disjoint from participants.

**After the repair given here:** 4, 7, 10(ii), 12, 14, 15, 17, 18(a), 19, 21(b).

**New, usable:** the bound ⌊(n − b)/(κ − b)⌋ on victims, and the stronger 20(b).

**Not as a theorem:** that evidence always exists (A5 across rosters); that an unsafe instance has unboundedly many
victims without b ≥ κ; tightness at every point, until the construction above is written out or taken from Tas, Tse and
Wang for a ledger used as the arbiter.

## Appendix: the check scripts

Run each with `python3 -I`. `lower.py` takes a few minutes. The last three pairs were run with 2,000 seeds each, the
first six with 6,000.

### commit.py

```python
"""Referee's own model. Heights at R1; commit carries lock receipts; exit statements Out/In as in the
paper; every statement about a jointly held object needs a receipt from each holder; participants'
memory of settled lanes is explicit."""
from collections import deque
from itertools import chain, combinations
C,F='com','fail'
def subs(x): return [frozenset(c) for r in range(len(x)+1) for c in combinations(x,r)]
class Cfg:
    def __init__(s,lanes,unsafe=(),dead=(),exit=False,memory='full',prune=False,index=False,D=1):
        # lanes: name -> (parts=((holders),version),...), arbs)
        s.lanes=lanes;s.unsafe=frozenset(unsafe);s.dead=frozenset(dead);s.exit=exit;s.memory=memory
        s.prune=prune;s.index=index;s.D=D
def counts(certs,holders,*st): return all((h,)+st in certs for h in holders)
def locks(c,certs,T): return all(counts(certs,hs,'lock',T,v) for hs,v in c.lanes[T][0])
def prefix(c,certs,T,o,n):
    return (o==F or locks(c,certs,T)) and all((r,'dec',T,o) in certs for r in c.lanes[T][1][:n])
def final(c,certs,T,o): return prefix(c,certs,T,o,len(c.lanes[T][1]))
def succ(c,S):
    certs,hold,arb,ht=S; H=dict(hold);A=dict(arb);G=dict(ht);out=[]
    def emit(add,must,h=None,a=None,g=None):
        nh=H if h is None else {**H,**h}; na=A if a is None else {**A,**a}; ng=G if g is None else {**G,**g}
        n=(certs|frozenset(add),tuple(sorted(nh.items())),tuple(sorted(na.items())),tuple(sorted(ng.items())))
        if n!=S: out.append((n,must))
    firsts={v[1][0] for v in c.lanes.values()}
    for r in firsts:
        if G[r]<c.D: emit((),r not in c.dead,g={r:G[r]+1})
    for T,(parts,arbs) in c.lanes.items():
        for j,(hs,v) in enumerate(parts):
            for h in hs:
                if h in c.unsafe:
                    emit([(h,'lock',T,v)],0)
                    if c.exit:
                        emit([(h,'out',T)],0)
                        for o in (C,F): emit([(h,'in',T,o)],0)
                    continue
                ver,lk,fz,own,mem,hist=H[h]; live=h not in c.dead
                refused=('ref',T) in mem
                if lk is None and ver==v and own and not refused:
                    emit([(h,'lock',T,v)],0,h={h:(ver,T,False,own,mem,hist)})
                def done(o,st):
                    m=mem|{('done',T)} if c.memory=='full' else frozenset()
                    emit(st,live,h={h:(ver+1,None,False,own and o!=C,m,hist+((T,o),))})
                if lk==T and not fz:
                    for o in (C,F):
                        if final(c,certs,T,o): done(o,[(h,'in',T,o)])
                if c.exit:
                    others=[p for i,p in enumerate(parts) if i!=j]
                    shown=any(counts(certs,q,'out',T) for q,_ in others)
                    if lk==T and not fz: emit([(h,'out',T)],live and shown,h={h:(ver,lk,True,own,mem,hist)})
                    # "has not locked for T": the instance can only consult what it remembers
                    if lk!=T and ('done',T) not in mem and not refused:
                        emit([(h,'out',T)],live and shown,h={h:(ver,lk,fz,own,mem|{('ref',T)},hist)})
                    if lk==T and fz:
                        O=[counts(certs,q,'out',T) for q,_ in others]
                        I=[[o for o in (C,F) if counts(certs,q,'in',T,o) and final(c,certs,T,o)] for q,_ in others]
                        if all(O): done(F,[(h,'exited',T,F)])
                        if all(a or b for a,b in zip(O,I)):
                            for o in {o for b in I for o in b}: done(o,[(h,'exited',T,o)])
        for i,r in enumerate(arbs):
            for o in (C,F):
                if i==0: en=(o==C and G[r]<c.D and locks(c,certs,T)) or (o==F and G[r]>=c.D)
                else: en=prefix(c,certs,T,o,i)
                if r in c.unsafe:
                    said=any((r,'dec',T,x) in certs and prefix(c,certs,T,x,i) for x in (C,F))
                    emit([(r,'dec',T,o)],en and not said and r not in c.dead); continue
                if c.index and i==0 and o==C and any(A.get((r,U))==C and U!=T and set(c.lanes[U][0])&set(parts) for U in c.lanes): en=False
                if en and (r,T) not in A: emit([(r,'dec',T,o)],r not in c.dead,a={(r,T):o})
            if c.prune and i==0 and r not in c.unsafe and A.get((r,T)) and G[r]>=c.D:
                a=dict(A);del a[(r,T)]; out.append(((certs,hold,tuple(sorted(a.items())),ht),0))
    return out
def convicted(certs):
    bad=set()
    for x in certs:
        if x[1]=='dec' and (x[0],'dec',x[2],F if x[3]==C else C) in certs: bad.add(x[0])
        if x[1]=='out' and any((x[0],'in',x[2],o) in certs for o in (C,F)): bad.add(x[0])
        if x[1]=='lock' and any(y[0]==x[0] and y[1]=='lock' and y[3]==x[3] and y[2]!=x[2] for y in certs): bad.add(x[0])
    return bad
def run(c):
    hs=sorted({h for p,_ in c.lanes.values() for q,_ in p for h in q if h not in c.unsafe})
    fs={v[1][0] for v in c.lanes.values()}
    s0=(frozenset(),tuple((h,(0,None,False,True,frozenset(),())) for h in hs),(),tuple(sorted((r,0) for r in fs)))
    seen={s0};q=deque([s0]);V=set();ev=[]
    while q:
        s=q.popleft();n=succ(c,s);H=dict(s[1]);quiet=not any(m for _,m in n);g=convicted(s[0])
        if g-c.unsafe: V.add('FRAMED')
        for T,(parts,arbs) in c.lanes.items():
            res=set()
            for hs_,v in parts:
                for h in hs_:
                    if h in H:
                        o=[o for t,o in H[h][5] if t==T]
                        if len(o)>1: V.add('TWICE')
                        res|=set(o)
                        if quiet and H[h][1]==T and h not in c.dead: V.add('A3')
            if len(res)>1: V.add('A1');ev.append(g)
            if C in res and not locks(c,s[0],T): V.add('A2')
        # one object committed to counterparties in two lanes
        sold={}
        for T,(parts,arbs) in c.lanes.items():
            hs_,v=parts[0]
            if any((T,C) in H[h][5] for q2,_ in parts[1:] for h in q2 if h in H): sold.setdefault(hs_[0],[]).append(T)
        if any(len(x)>1 for x in sold.values()):
            V.add('SOLD2'); 
            if not g: V.add('SOLD2-NOEV')
        for t,_ in n:
            if t not in seen: seen.add(t);q.append(t)
    return V,ev,len(seen)
def lane(k,m): return {'T':(tuple(((f'P{i}',),0) for i in range(1,k+1)),tuple(f'R{i}' for i in range(1,m+1)))}
if __name__=='__main__':
    tot=0
    for k,m in ((2,1),(2,2),(3,1),(3,2)):
        L=lane(k,m);P={f'P{i}' for i in range(1,k+1)};R=set(L['T'][1]);bad=N=0
        for u in subs(sorted(P|R)):
            for d in subs(sorted(P|R)):
                V,ev,n=run(Cfg(L,u,d));N+=n;w=set()
                if R<=u and len(P-u)>1:w.add('A1')
                if R&d and (P-u)-d:w.add('A3')
                if V!=w or any(not R<=e for e in ev):bad+=1
        print('chain',k,m,'states',N,'mismatches',bad,flush=True)
    for k,m in ((2,1),(3,1),(2,2),(3,2)):
        L=lane(k,m);P={f'P{i}' for i in range(1,k+1)};R=set(L['T'][1]);bad=noev=fr=N=0
        for u in subs(sorted(P|R)):
            V,ev,n=run(Cfg(L,u,(),exit=True));N+=n
            w=len(P-u)>1 and (R<=u or (k>2 and bool(P&u)))
            bad+=('A1' in V)!=w; fr+='FRAMED' in V or 'TWICE' in V or 'A2' in V
            noev+=any(not(R<=e or e&P) for e in ev)
        for d in subs(sorted(P|R)):
            V,_,n=run(Cfg(L,(),d,exit=True)); bad+=('A3' in V)!=(bool(P&d) and bool(P-d))
        print('exit',k,m,'states',N,'mismatches',bad,'framed/twice/A2',fr,'A1 states without evidence in some assignment',noev,flush=True)
    print('exit, participant memory = lock table of Section 11, all safe:',run(Cfg(lane(2,1),exit=True,memory='table'))[0])
    for m in (1,2): print('R1 prunes, all safe, m =',m,run(Cfg(lane(2,m),prune=True))[0])
    J={'T':(((('I','E'),0),(('P2',),0)),('R1',))}
    print('joint, no exit, all safe:',run(Cfg(J))[0]); print('joint + exit, all safe and live:',run(Cfg(J,exit=True))[0])
    for nm,a2 in (('two arbiters','R2'),('one arbiter, index rule','R1')):
      for v in (0,1):
        for hs in (('I',),('I','E')):
            Q={'T':(((hs,0),(('P2',),0)),('R1',)),'U':(((hs,v),(('P3',),0)),(a2,))}
            res={}
            for u in subs(sorted(set(hs)|{'R1',a2})):
                V,_,_=run(Cfg(Q,u,index=a2=='R1'))
                if 'SOLD2' in V: res[','.join(sorted(u)) or 'none']=('A1' if 'A1' in V else '')+(' some-state-no-evidence' if 'SOLD2-NOEV' in V else '')
            print('two lanes;',nm,'; second version',v,'; holders',hs,'; sold twice iff unsafe in',res,flush=True)
```

### lower.py

```python
"""Runs the proof of the liveness trade-off as an algorithm on many protocols: from a committing run it
builds W^a_j and the split executions, simulates them, and demands one concrete violation."""
import random,sys
from collections import Counter
class Proto:
    def __init__(s,m,kind,seed): s.m=m;s.kind=kind;s.r=random.Random(seed);s.t={}
    def rnd(s,key,ws):
        if key not in s.t: s.t[key]=s.r.choices(range(len(ws)),ws)[0]
        return s.t[key]
    # local state = frozenset of inputs consumed + outputs; step -> new outputs
    def react(s,i,seen,outs):
        if i[0]=='P':
            if 'req' in seen and ('lock',) not in outs: yield ('lock',)
            if any(o[0]=='apply' for o in outs) or 'req' not in seen: return
            c={x[0] for x in seen if x!='req' and x[1]==('v','c')};f={x[0] for x in seen if x!='req' and x[1]==('v','f')}
            if s.kind=='all': yield from ([('apply','c')] if len(c)==s.m else [('apply','f')] if len(f)==s.m else [])
            elif s.kind.startswith('q'):
                q=int(s.kind[1:]); yield from ([('apply','c')] if len(c)>=q else [('apply','f')] if len(f)>=q else [])
            else:
                x=s.rnd((i,frozenset(c),frozenset(f)),[2,1+3*len(c)*(not f)+len(c),1+3*len(f)*(not c)+len(f)]) if c|f else 0
                if x: yield ('apply','cf'[x-1])
        else:
            if any(o[0]=='v' for o in outs): return
            L=('P1',('lock',)) in seen and ('P2',('lock',)) in seen;t='tick' in seen
            c=frozenset(x[0] for x in seen if x!='tick' and x!='req' and x[1]==('v','c'));f=frozenset(x[0] for x in seen if x!='tick' and x!='req' and x[1]==('v','f'))
            if s.kind=='all':   # the chain
                n=int(i[1:]);pre={f'A{j}' for j in range(1,n)}
                if n==1: yield from ([('v','c')] if L else [('v','f')] if t else [])
                elif L and pre<=c: yield ('v','c')
                elif pre<=f: yield ('v','f')
            elif s.kind.startswith('q'): yield from ([('v','c')] if L else [('v','f')] if t else [])
            else:
                x=s.rnd((i,L,t,c,f),[1 if t else 3,(6 if L else 0)+(2*len(c) if L else 0),(5 if t else 0)+2*len(f)])
                if x: yield ('v','cf'[x-1])
class W:
    def __init__(s,p,names): s.p=p;s.seen={n:frozenset() for n in names};s.outs={n:() for n in names}
    def copy(s): w=W(s.p,[]);w.seen=dict(s.seen);w.outs=dict(s.outs);return w
    def take(s,n,x):
        if x in s.seen[n]: return
        s.seen[n]|={x}
        while True:
            new=[o for o in s.p.react(n,s.seen[n],s.outs[n]) if o not in s.outs[n]]
            if not new: break
            s.outs[n]+=tuple(new[:1])
    def applied(s,n): return next((o[1] for o in s.outs[n] if o[0]=='apply'),None)
    def inputs(s,n,src): 
        own=['req'] if n[0]=='P' else ['tick']
        return [(a,o) for a in src for o in s.outs[a] if o[0]!='apply' and a!=n]+own
    def alone(s,side):     # fixed fair rule: statements of the side first, own inputs last
        while True:
            done=True
            for late in (0,1):
                for n in side:
                    for x in s.inputs(n,side):
                        if (x in('req','tick'))==bool(late) and x not in s.seen[n]: s.take(n,x);done=False
                if not done: break
            if done: return s
def violation(p,m,l,rng):
    A=[f'A{i}' for i in range(1,m+1)];names=['P1','P2']+A
    for _ in range(40):
        w=W(p,names);E=[]
        while not(w.applied('P1') and w.applied('P2')):
            ch=[(n,x) for n in names for x in w.inputs(n,names) if x not in w.seen[n]]
            if not ch: break
            nt=[c for c in ch if c[1]!='tick'];n,x=rng.choice(nt if nt and rng.random()<.95 else ch);E.append((n,x));w.take(n,x)
        if w.applied('P1')=='c'==w.applied('P2'): break
    else: return None
    if 2*l>m: L1,L2=A[:l],A[m-l:]
    else: L1,L2=A[:m-l],A[m-l:]
    Q=[a for a in L1 if a in L2];S1=['P1']+L1;S2=['P2']+L2
    pre=[W(p,names)]
    for n,x in E: v=pre[-1].copy();v.take(n,x);pre.append(v)
    out=[]
    for j,v in enumerate(pre):
        for me,ot,S in(('P1','P2',S1),('P2','P1',S2)):
            w=v.copy().alone(S)
            if w.applied(me)=='c' and ('lock',) not in w.outs[ot]: out.append('V')
            if ('lock',) in w.outs[me] and not w.applied(me): out.append('IT')
    def split(j,first,second):   # Q in two copies; only Q may start from different prefixes
        w1,w2=pre[first].copy(),pre[second].copy()
        if first!=second: assert E[j][0] in Q
        a=w1.alone(S1).applied('P1');b=w2.alone(S2).applied('P2'); return a and b and a!=b
    for j in range(len(pre)):
        if split(j,j,j): out.append('AG')
        if j+1<len(pre) and E[j][0] in Q and (split(j,j,j+1) or split(j,j+1,j)): out.append('AG')
    return out
tot=Counter();none=0;runs=0;rng=random.Random(7)
for m,l in((2,1),(3,1),(3,2),(4,2),(4,3),(5,3),(5,4),(2,2),(3,3)):
    c=Counter();no=nont=0
    for sd in range(6000):
        r=violation(Proto(m,'random',sd),m,l,rng)
        if r is None: nont+=1;continue
        if not r: no+=1
        for x in set(r): c[x]+=1
        if r and set(r)=={'AG'}: c['only AG']+=1
    fixed={k:sorted(set(violation(Proto(m,k,0),m,l,rng) or [])) for k in ['all']+[f'q{q}' for q in range(1,m+1)]}
    print(f'm={m} l={l}: at most s={max(0,2*(m-l)) if 2*l>m else m} safe arbiters in the split; random protocols with NT {6000-nont}, WITHOUT a violation {no}, kinds {dict(c)}\n    chain/quorum protocols: {fixed}',flush=True)
```

### forks.py

```python
"""How many pairwise contradictory certificates can one roster issue? Honest members sign one fork each."""
from itertools import product
for n,k in((4,3),(5,4),(7,5),(8,6),(10,7)):
    row=[]
    for b in range(2*k-n,n):
        h=n-b;need=max(0,k-b)
        if need==0: row.append((b,'unbounded'));continue
        best=0
        for N in range(1,h+1):
            # brute force: assign each honest member to a fork (symmetric members: enumerate counts)
            def parts(left,slots): 
                if slots==0: yield ();return
                for x in range(left+1):
                    for r in parts(left-x,slots-1): yield (x,)+r
            if any(all(x>=need for x in q) for q in parts(h,N)): best=N
        assert best==h//need; row.append((b,best))
    print(f'n={n} kappa={k}: Byzantine b -> max pairwise contradictory certificates',row)
```
