# Fourth reader: anchors, threshold rules, evidence, dictionaries

22 December 2026, on `main.tex` at commit 5004695. Line numbers are lines of `main.tex`. I formed my view from the paper, the notes and the model
before opening the three earlier reports. Nothing here has been applied to the paper.

## Overall

**This round found a real hole, again in the rules for following an instance across a roster change (1a).** An entry as defined does not contain the quorum
that the threshold rule is computed from. A stranger's record can name the true epoch, roster and closing digest with a false quorum. One Byzantine member
of an otherwise safe arbiter then breaks agreement. The repair is a few words, and with it I could not break the rules: a complete enumeration of the
combination that no earlier run covered finds nothing.

Two statements are also wrong or open as written: "safe" across epochs says too little about a participant (1b), and the conviction of f + 1 members
fails for a roster whose numbers an unsafe predecessor chose (2a). The paragraph on the open case misplaces the blame (3b), and most of that case can be closed.

## Verdicts

| Item | Verdict |
|---|---|
| 1. Entries, (V1), (V2) | **Wrong as written** (1a), correct with the repair |
| 1. Proposition 22 | **Correct** as a statement about accepted statements, once an entry fixes the quorum. Its use as the definition of "safe" (l. 436) is a **gap** (1b) |
| 1. Proposition 23(a) | **Correct** |
| 2. Corollary 4 | **Correct**, given 1b |
| 2. Theorem 10(iii), contradictory pair | **Correct** |
| 2. Theorem 10(iii), at least f + 1 | **Gap** for rosters named by an unsafe one; repair 2a |
| 2. Theorem 13(b) | **Correct with a repair**: "one epoch" must be "one roster" (2b) |
| 2. Proposition 23(b) | **Correct** |
| 3. Lemma 2 | **Correct**. The judge needs one more check on heights (4c) |
| 3. Lemma 20 | **Correct with a repair** of an edge case (3a) |
| 3. The open case (l. 1743) | **Stated inaccurately** (3b); repair and a stronger lemma supplied |
| 4. Every pair stays contradictory from any inherited state | **Correct** for the rules as Table 1 states them. Two sentences allow an implementation in which it is false (4a) |
| 4. Can planted state block a lane | **Yes**. Within the assumptions, but not said (4b) |
| 5. Theorem 12, two outcomes | **Correct**. Agreement at the bound is untouched |
| 5. Theorem 12, termination | **Correct**. Whole runs now enumerated for (m, l) = (2, 2) and (3, 2) |
| 6. The model | Reproduces `run.out` byte for byte. It cannot see 1a or 1b; two of its rows test less than they seem to (6) |

## 1. Following an instance (l. 1082 to 1194)

**1a. The quorum is not part of an entry. Wrong as written (l. 283, 1102, 1106 to 1108).** An entry is "an epoch e, its roster, and the closing digest". The
threshold κ(e) is computed from n(e) and q(e) (l. 175). The hand-off names q(e + 1), but (V1) records only "the epoch e + 1, the roster named, and H_e", and nothing says where q
comes from at an anchor. Successors are shared between lanes because they are "stored with the entry they follow" (l. 1113).

> Every roster is safe. F names the arbiter R with the true anchor (1, N, H_0) and the rule "the quorum". A stranger founds a lane at I_1 whose record names R with the same epoch, the same members, the same
> digest and the same rule, and says that the quorum is 1. One Byzantine member of N signs a hand-off to a roster of the stranger's. In that lane it counts, and I_1 records it as the successor of
> (1, N, H_0) under the rule "the quorum". In T, I_1 walks from F's own anchor to the stranger's roster, which certifies fail. R commits, and I_2 applies commit.

This is Proposition 23(a) again under the new rule. With m arbiters it needs one Byzantine member in each; for "the quorum and c more" it needs 1 + c. Misrepresenting a participant gives a commit against a lock that was never made. The rule "the larger of q(e) and ⌊2n(e)/3⌋ + 1" resists,
since n can be counted. If "roster" is meant to include its quorum, the design is right and only the text is not; but an implementer who keys the dictionary by what l. 1102 lists builds the hole.
*Repair:* "An entry consists of an epoch, its roster *with its size and the numbers q and f*, and the closing digest. Two entries are equal only if all of these are." Say the same of the anchor at l. 283 and of the successor at l. 1108.
Three places also omit that a successor is kept *per rule*, as (V1) says: l. 384, l. 1066 (the key of the dictionary) and l. 1113. Without it a stranger's weaker rule records a successor for a lane with a stricter one.

**1b. "Safe" says too little about a participant. Gap (l. 434 to 437, 1155).** Across epochs, "safe" is defined as "the hypothesis of Proposition 22 holds". That hypothesis speaks only of moments at which a verifier of the lane counts a
certificate. Nobody in the lane counts a participant's certificates after its lock.

> k = 2. I_1 locks in epoch 1 and every verifier accepts the lock. I_1 hands off to a roster that is wholly corrupt while it serves. No verifier of T counts anything under it, so the hypothesis holds and I_1 is "safe". That roster
> applies commit for T. R is safe and certifies fail, and I_2 applies fail. Theorem 3 is false under this definition. So is the part of Theorem 6 that says the object stays locked.

The proofs of Theorems 3 and 6 use that a participant's *own* statements lie on one valid chain. Proposition 22 gives this only for statements that verifiers accept. For arbiters that is enough.
*Repair:* "Where an instance changes its roster, *safe* means that the roster of each of its true entries is safe until it has handed off, and that the hypothesis of Proposition 22 holds." Then the argument of the proposition also covers the statements a roster certifies while it serves.

**1c. The proof of Proposition 22 is right**, with 1a. I checked each step:
- *One true entry per epoch.* Both receipts exist at the later moment, when the roster is still safe, and they share a signer honest at that moment. Its one H, (F1) to (F4) and Lemma 20 give one digest. One valid last block names one roster.
- *The walk.* A successor recorded in another lane, or for a later entry before an earlier one, was counted under the same true entry. The hypothesis covers it, since it names other lanes with the same rule. A stranger's F' anchored *before* F's anchor, at a true entry whose roster is
  corrupted by now, records a false successor of that earlier entry only. F's walk never reads it.
- *Accepted statements.* A counted digest and the true H_e share an honest signer, and nothing valid extends H_e within the epoch.
- *A false digest cannot rejoin.* An entry with a false H stays different from the true one of its epoch, and all later closing digests extend it.
- *Late joiners.* A misled member signs under a false H for its whole epoch. That costs liveness only, as the text says.

Wording: "a true entry of *that* epoch" (l. 1155) refers to nothing; it means the epoch of F's anchor. The sufficient condition at l. 1174 is right for certificates a verifier *acts on*. A repeated hand-off shown after the successor is recorded still "counts under" the old entry by the letter of (V1), so let the hypothesis say "records a successor or accepts a statement on".

**1d. The check that was missing.** `fence.py` enumerates one lane in which the arbiter or a participant hands off twice. It combines false anchors (a forged roster, or the true one with a false digest or a false quorum), retired rosters corrupted later, false hand-offs
to forged and to true rosters, members joining from old anchors who may be misled, and recording in any order and any lane.

| Rules | X = R | X = I_1 |
|---|---|---|
| as meant (quorum in the entry), anchor at epoch 1; 2 | none (2,010; 746 states) | none (2,195; 928) |
| the same, arbiter unsafe, validity only | | none (5,026) |
| quorum not in the entry | **A1** (394,590) | **A2** (223,659) |
| retired rosters corrupted at any time | A1 (252,041) | |
| the carried closing digest not checked | A1 (2,456) | |
| start from the newest entry | A1 (16,842) | |
| 1b: serving roster unsafe, nobody in the lane counts under it | | **A1**, A2 (4,426) |

States are small because links that no walk of the lane reads are dropped. One forged roster stands for all, and two honest members of a new roster join at once. Agreement and validity are checked, liveness is not.

**1e. Proposition 23(a) is right.** One nuance: for the second way of choosing, the stranger's anchor must carry the epoch number of F's anchor; "or a later one" serves the first way only.

## 2. The threshold rule

**The exact conditions.** For each epoch e that the lane sees:
- *Agreement and validity:* b(e) ≤ 2κ(e) − n(e) − 1 whenever a certificate under a true entry is counted. The paper states this (l. 169, 434, 1155).
- *Conviction of f + 1:* 2κ(e) − n(e) ≥ f(e) + 1.
- *Receipts at all:* κ(e) ≤ the number of honest members that have not crashed.

The paper gets the second from κ(e) ≥ q(e), with q = n − f − c and n ≥ 3f + 2c + 1. Then 2q − n = n − 2f − 2c ≥ f + 1. That is right for a roster whose numbers satisfy those relations.

**2a. Nobody checks the numbers. Gap (l. 211, 584, 595, 1085, 1107).** The hand-off names n and q, and an unsafe roster may write what it likes. Let it name four members with quorum 2. Under the rule "the quorum", two members certify commit and the other two fail. Both safe participants accept, the pair is of one roster and one epoch, and
2κ − n = 0 members are convicted, where Theorem 10(iii) promises f + 1. The same applies to Theorem 15, Theorem 24(b) and A5. Agreement is not at stake, since the arbiter was unsafe already.
*Repair:* the hand-off names f as well, and (V1) refuses to record a successor, and a record F is not well formed, unless q ≤ n and 2q − n ≥ f + 1. The state machine must refuse such a hand-off too: a safe roster can otherwise be led to name one.

**Growing and shrinking in mid-lane.** With the rule nothing breaks. Each certificate is judged by the numbers of its own entry, and a lock from a roster of 4 and a commit from one of 10 never need to intersect. Corollary 4 holds because one anchor and one rule give the same κ(e) in both roles. Theorem 10(iii) uses κ_i(e) of the one epoch.

**2b. Theorem 13(b)** says "in one epoch of I". After an unsafe hand-off two rosters can carry one epoch number, and each has its own n, b and count. Read "by one roster in one epoch". Two closing digests for the same roster do no harm: an honest member carries one H, so the disjointness argument stands.

**Proposition 23(b)** is right as restated, including the last remark that 2κ − n(e) can be zero.

## 3. Evidence

**An honest member with durable records.** Lemma 2 convicts none. The two receipts may even carry different H, and then no honest member signed both. The judge must read heights as in 4c.

**3a. Lemma 20, an edge (l. 146 to 155, 1091).** "Extends" includes equality, so (F2) and (F4) allow an honest member of epoch e to sign D = H_{e−1}. Its last block holds the hand-off of epoch e − 1, and an unsafe predecessor can put a second one there that names epoch e + 1. The member would later
sign the real H_e. Both are digests signed in epoch e with "the hand-off in the last block", and it is convicted.
*Repair:* a finality message of epoch e is for a D that properly extends H, and no other counts; in Lemma 20 both hand-offs were made in the epoch of the certificates.

**3b. The open case is stated inaccurately (l. 1743 to 1748).** "One of two things happened: the earlier roster signed a chain that the later one does not continue, or the later roster contradicted the state it inherited."
- *The first case always convicts*, not only "if the earlier roster closed both chains". The commit was accepted on a digest D of epoch e, and the other verifier recorded H_e. If D is not a prefix of H_e, two certificates of one roster are on digests that are not on one chain, or D runs past the closing. By (F2) and (F3) no honest
  member signed both. The proof is one path: the block at the statement's height under D is not the one under H_e, or H_e is shorter.
- *There is a third case, and in it the later roster is innocent.* The earlier roster closes with Commit(T) on its chain and a state that has no record of T. The later roster starts from that state, as (F1) and (F4) tell it to, and certifies fail correctly. The paper's sentence blames it for that.

*Telling the cases apart does not need re-execution*, if the state roots under the closing digests can be opened at the place of T:

> **Lemma (evidence across rosters).** Let two verifiers with the same anchor and rule have accepted Commit(T) and Fail(T) of R_1, or the two endorsements of a later arbiter. Suppose the record of T under each closing digest between the two can be shown. Then at least 2κ(i) − n(i) members of some one roster i are convicted, and no honest one.
>
> *Proof.* If the walks part at an entry, the two hand-off receipts under it convict: by Lemma 20, or, if one digest names two rosters, by Lemma 2. Otherwise compare each accepted statement with the closing digest of its epoch, if one is recorded. If it is not in that chain, the first case above convicts. If both statements were made in one epoch, Lemma 2 does. So
> let s be made in epoch j, s' in a later epoch j', with s in ch(H_j). A commit at a height of d or more, or a fail below d, convicts everybody who signed for it. This settles s = Fail(T). Otherwise s wrote a record that no rule removes. If the record is missing under H_j, every signer of H_j is Byzantine, since an honest one executed s and found the state at the end.
> If it is present under H_{i−1} and missing under H_i, the same holds for the signers of H_i. If it is present under H_{j'−1}, no honest member of roster j' executed s', and every signer of the receipt for s' is Byzantine. ∎

`across.py` runs this judge on three epochs of one or two blocks, every honest or unsafe choice for each roster, every claimed record and one fork per roster: 30,623,445 pairs, somebody convicted in each, an honest roster never. In 14,318 pairs the later roster is honest: the third case occurs. (This lemma is mine and has had no reader.)

What stays open is narrower: an unsafe roster that does not serve the paths into its closing state, or closes over a root that cannot be opened at T; and statements whose guard keeps no permanent record.
*Suggested text:* "Three things can have happened. The earlier roster signed a chain that the later one does not continue; two certificates then convict it. Or it closed with a state that does not follow from its chain. Or a later roster contradicted the state it inherited. Which of the last two it was can be read from the record of T under the closing digests, if somebody can open them. If nobody can, there is no evidence."

**Does every violation the paper calls attributable give a pair?** Yes. Theorem 10(iii) claims a pair per arbiter "each by the roster that made the statement", and the hand-off receipt with the path supplies it in the second case of (V2). The count f + 1 needs 2a.

## 4. Dictionaries and inherited state

**4a. The pairs.** I went through each pair of Section 3 and `Out`/`In`. `planted.py` starts one participant from all 1,536 states of one object (version, lock, frozen flag, two consumed entries, refusals; two lanes on version 1 and one on 2) with every final certificate available. The honest chain never holds a contradictory pair under the rules of Table 1 (14,420 states). At an
arbiter the claim is direct: `Commit` and `Endorse` write the place that the next guard reads, and heights separate `Fail` before `Commit`. Two sentences permit an implementation that fails:
- *"T can never lock and is as good as refused" (l. 1250).* If a participant therefore certifies `Out(T)` without recording the refusal, planted state convicts it: the consumed entry for version 1 says "another operation" while the object is still free at version 1. The member signs `Out(T)`, then T is applied and it signs `In(T, fail)`. Reading the object's version in place of the entry fails as well, if the inherited object is ahead and
  locked for a lane whose outcome moves it back to an earlier version. *Repair:* `Freeze` always records the refusal unless T itself was applied.
- *The consumed entry on `Apply`.* If an entry for (x, v) is already there, the application must overwrite it or be invalid. If it is left, `Out(T)` can follow `In(T, o)`.

The effect "free at version v_j + 1" must be read literally. An implementation that adds one to the current version gives two applications for one lane when the inherited lock is on an earlier version, unless `Apply` also checks that the version is v_j. The proof of Theorem 3 (l. 446) assumes that check and Table 1 does not list it. Add it.

**4b. Planted state can block a lane.** Let the root hold a hash that nobody can open at the place of T, or over a whole subtree. Then no path exists for T, `Commit`, `Fail`, `Endorse` and `Apply` all lack one, and the lane waits for ever although the present roster is honest and live. A planted endorsement of T without a statement does the same. No theorem is contradicted, because an
instance with an unsafe earlier roster is not safe. Say it at l. 1077 to 1080: a tree placed by key protects the successor's members from conviction, and does not make the instance answer.

**4c. The tree of blocks is an inherited structure too (l. 213 to 215, 1628 to 1631).** Section 7.3 treats the dictionaries and the objects. The append-only tree has the same problem: an unsafe roster can close with a root that states five blocks and holds `Fail(T)` at position ten. An honest successor that extends the root by paths keeps that leaf. It orders `Commit(T)` at height six. A path under its digest at length eight then shows
`Fail(T)` at height ten, after H, and Lemma 2 "convicts" it. *Repair:* a path to a position at or beyond the number of blocks that D commits to proves nothing, for judges and verifiers alike. One sentence in Section 11 is enough.

## 5. Theorem 12

**The clause for two outcomes does not touch agreement.** With s ≥ 2(m − l) + 1 safe arbiters, two sets of l share a safe arbiter, and it prepares once per view. Two prepared certificates of one view for different outcomes cannot both exist, so the clause never applies in an execution for which agreement is claimed. The induction uses "*the* highest one in J", which is then well defined.
Without that many safe arbiters agreement is not claimed. For termination the clause makes every proposal of a live coordinator valid. In a view with a live coordinator no second outcome can gather l prepares, since m − l < l.

**Termination, whole runs.** `term.py` enumerates the protocol from view 1, message by message, without the reduction to one clock and one target. Stabilization may come at any moment while no live arbiter is past view g, and before that messages may wait without bound. The other m − l arbiters may supply any statement at any moment. It stops at the first view after g with a live coordinator and vτ > 4β. In
every run all live arbiters accept there before any of them leaves, and no state is stuck. After stabilization each view allows finitely many steps, so this is termination and not only safety.

| m, l | β, τ, g | Coordinator orders | States per order | Result |
|---|---|---|---|---|
| 2, 2 | 1, 5, 1; 1, 2, 2; 1, 1, 2; 2, 5, 1 | 1 each | 3,404; 14,436; 8,440; 16,149 | all accept |
| 3, 2 | 1, 5, 1 | all 6 | 84,448 to 297,082 | all accept |
| 3, 2 | 1, 2, 2 | all 6 | 662,137 to 963,987 | all accept |
| 3, 2 | 1, 1, 1 (target view 5 or 6) | all 6 | 420,911 to 563,937 | all accept |
| 3, 2 | 1, 2, 1, target forced to view 2, so vτ = 4β | all 6 | | an arbiter leaves too early, in each |
| 3, 3 | 1, 5, 1 | | | not finished: I stopped it at 9.5 GB |

Outcomes are left out of the state, by the two sentences on termination above. The last forced row confirms that vτ > 4β is sharp. Steps (i) and (ii) of the proof now have an exhaustive counterpart for l = 2 and these g; the theorem for all v rests on the proof, which I find correct.

## 6. The model

`python3 -I run.py` printed "all as predicted: True" after 370 s, and its output is identical to `run.out`. Does the code model the rules as the paper states them?
- **`follow.explore`** gives each entry only a kind and an epoch. A false anchor with the true roster and digest cannot be expressed, so 1a was invisible. It has no late corruption, as the notes say.
- **`follow.closings` (row G5)** puts each honest member on exactly one of the two closings before it counts. "None honest" is then true by construction. The row checks the count 2κ − n, not the protection of honest members, which rests on the proof.
- **`follow.judge` (row G4)** likewise builds the honest roster's part with at most one of the two statements. It is a sound test of the *other* three ways to find the start of the epoch.
- **`dictionary.placed` (row K2)** checks one insertion and one lookup in an otherwise arbitrary tree. That matches the claim, and the argument at l. 1077 carries the rest. Blocking by junk (4b) is not reported there.
- **`roster.explore`** checks agreement, validity and termination of the lane and has nothing on a serving roster that is unsafe (1b).
- **`tradeoff.views`** allows the clause for two outcomes, so row T2 covers agreement with it. **`views.py`** follows the rules of Theorem 12 as written.

## Against the earlier reports

1a is what is left of READER-3's 2a after its repair: that report asked for "the same roster and the same closing digest", and the threshold then became a function of q. 2a is new with the threshold rule. 3a follows from the new Lemma 20. 1b has been there since "safe" was first defined through the fence. 3b goes beyond 1d of READER-3.

## Code

My own, none of the author's functions.

### `fence.py`

```python
"""One lane, X in {R, P1} with up to two hand-offs. Combined: stranger lanes with false anchors, retired rosters
corrupted later, honest members joining from old anchors, false hand-offs beside true ones.
Entry = (epoch, roster, digest before, quorum tag). Rosters: N1..N3 true, n=4, f=1, quorum 3; Z = forger's.
Digest: h<e> = true closing digest of epoch e, x = any other."""
import sys
from collections import deque
C,F="commit","fail"
def T(e): return (e,"N%d"%e,"h%d"%(e-1),"q")
def run(x,rule="entry",fence=True,bind=True,keyq=True,anchor=1,E=3,links=3,serve=True,runsafe=False,cap=6_000_000):
    vs=tuple(v for v in("P1","P2","R") if v!=x)
    # state: now, cor, camps((true,false) for e=2..E), store per verifier, parts, dec, said
    s0=(1,frozenset(),((0,0),)*(E-1),((),)*2,((False,""),(False,"")),frozenset(),frozenset())
    def nxts(e):
        out=[(e+1,"Z","x","q"),(e+1,"N%d"%(e+1),"x","q")]
        return out
    def anycert(s,en):
        """can the forger get any certificate that counts under this entry?"""
        now,cor,camps,*_=s; e,n,h,q=en
        if n=="Z" or q=="low" or e in cor: return True      # low: one byzantine member signs
        if h=="x":  return e>1 and camps[e-2][1]>=2           # misled honest members and the byzantine one
        if not bind: return e>1 and camps[e-2][1]>=2
        return False
    def keep(d):
        if rule=="newest": return tuple(sorted(d.items()))
        use={}
        for e in range(anchor,E):
            k=T(e)
            while k in d and k not in use: use[k]=d[k]; k=d[k]
        return tuple(sorted(use.items()))
    def walk(store):
        d=dict(store)
        if rule=="newest":
            en=max([T(anchor)]+[b for _,b in store],key=lambda b:(b[0],b[1]=="Z")); return [en]
        w=[T(anchor)]
        while w[-1] in d: w.append(d[w[-1]])
        return w
    def accept(s,i,what):
        now,cor,camps,stores,parts,dec,said=s
        w=walk(stores[i]); made={a:b for a,b in said}
        en=w[-1]
        if anycert(s,en): return True
        if en==T(en[0]) and made.get(what)==en[0]: return True
        for a,b in zip(w,w[1:]):
            if b[2]=="x": return True      # ch(x) holds anything the forger likes
            if a==T(a[0]) and made.get(what)==a[0]: return True
        if rule=="newest" and en==T(en[0]) and made.get(what,99)<=en[0]: return True
        return False
    def succ(s):
        now,cor,camps,stores,parts,dec,said=s; out=[]
        def alive(e): return e==1 or camps[e-2][0]>=2
        if now<E and alive(now): out.append(("X hands off epoch %d"%now,(now+1,cor,camps,stores,parts,dec,said)))
        for e in range(1,now):
            ok=not fence or all(T(e) in dict(st) for st in stores) or e<anchor
            if e not in cor and ok: out.append(("retired roster %d corrupted"%e,(now,cor|{e},camps,stores,parts,dec,said)))
        for e in range(2,now+1):
            t,f=camps[e-2]
            if t+f==0:
                for nt,nf,ok in((2,0,True),(0,2,any(c<e for c in cor))):
                    if ok:
                        c=list(camps);c[e-2]=(nt,nf); out.append(("two honest members of roster %d join %s"%(e,"true" if nt>t else "FALSE"),(now,cor,tuple(c),stores,parts,dec,said)))
        for i in(0,1):
            d=dict(stores[i])
            def rec(k,b,lab):
                if k in d or len(d)>=links: return
                n=list(stores); n[i]=keep({**d,k:b})
                if n[i]==stores[i]: return
                out.append(("%s records %s -> %s%s"%(vs[i],k,b,lab),(now,cor,camps,tuple(n),parts,dec,said)))
            for e in range(1,E):
                if e<now: rec(T(e),T(e+1),"")
                # keys a stranger's or an own lane may start from or reach
                for k in(T(e),(e,"Z","x","q"),(e,"N%d"%e,"x","q")):
                    if anycert(s,k):
                        for b in nxts(e): rec(k,b," [forged]")
                if T(e)[1]!="Z" and e<=now:
                    k=T(e)[:3]+(("low",) if keyq else ("q",))
                    for b in nxts(e): rec(k,b," [stranger's anchor: true roster and digest, false quorum]")
        def when(p): return now if p==x else 1
        def acc(p,what):   # p verifies
            y="R" if what in(C,F) else what[1]
            if y!=x: return any(a==what for a,_ in said) or (runsafe and y=="R")
            return accept(s,vs.index(p),what)
        for j,p in enumerate(("P1","P2")):
            q=("P2","P1")[j]; lk,ap=parts[j]
            if p==x and not alive(now): continue
            if not lk:
                n=list(parts);n[j]=(True,"")
                out.append((p+" locks",(now,cor,camps,stores,tuple(n),dec,said|{(("lock",p),when(p))})))
            elif not ap:
                for o in(C,F):
                    if acc(p,o) and (o==F or acc(p,("lock",q))):
                        n=list(parts);n[j]=(True,o)
                        out.append((p+" applies "+o,(now,cor,camps,stores,tuple(n),dec,said)))
        if not serve and x=="P1" and now>1:     # an unsafe serving roster of P1, under which no verifier counts
            for o in (C,F):
                if parts[0]!=(True,o): out.append(("P1's unsafe serving roster applies "+o,(now,cor,camps,stores,((True,o),parts[1]),dec,said)))
        if not dec and (x!="R" or alive(now)):
            if all((p==x and parts[j][0]) or acc("R",("lock",p)) if x!="R" else parts[j][0] for j,p in enumerate(("P1","P2"))):
                out.append(("R decides commit",(now,cor,camps,stores,parts,frozenset({C}),said|{(C,when("R"))})))
            out.append(("R decides fail",(now,cor,camps,stores,parts,frozenset({F}),said|{(F,when("R"))})))
        return out
    par={s0:None}; q=deque([s0]); bad={}
    while q:
        s=q.popleft(); parts=s[4]; got={o for _,o in parts if o}
        b=[]
        if len(got)>1 and not runsafe: b.append("A1")
        if C in got and not all(l for l,_ in parts): b.append("A2")
        for y in b: bad.setdefault(y,s)
        for l,t in succ(s):
            if t not in par:
                par[t]=(s,l); q.append(t)
        if len(par)>cap: print("CAP",end=" "); break
    tr={}
    for y,s in bad.items():
        p=[]
        while par[s]: s,l=par[s]; p.append(l)
        tr[y]=p[::-1]
    return len(par),tr
def show(t,want,*a,trace=False,**k):
    n,tr=run(*a,**k); print(f"{t}: {n} states; {sorted(tr) or 'none'}{'' if (set(tr)==want) else '  UNEXPECTED want '+str(want)}",flush=True)
    if trace:
        for y in sorted(tr): print("  ",y); [print("     ",i+1,l) for i,l in enumerate(tr[y])]
if __name__=="__main__":
    for x in("R","P1"):
        for a in(1,2): show(f"X={x} anchor {a}: rules as meant, everything combined",set(),x,anchor=a,links=9)
    show("X=P1, arbiter unsafe, validity only",set(),"P1",runsafe=True,links=9)
    show("X=R: fence off",{"A1"},"R",fence=False,links=9)
    show("X=R: carried closing digest ignored",{"A1"},"R",bind=False,links=9)
    show("X=R: newest entry",{"A1"},"R",rule="newest",links=1)
    for x,w in(("R",{"A1"}),("P1",{"A2"})): show(f"X={x}: entry without the quorum",w,x,keyq=False,links=9,trace=True)
    show("X=P1: serving roster 2 unsafe, no verifier counts under it",{"A1","A2"},"P1",serve=False,links=9,trace=True)
```

### `term.py`

```python
"""The view protocol of Theorem 12, whole runs, every schedule. l live arbiters, the other m-l do anything at any
moment (their claims and votes are always at hand). Outcomes are left out: with the clause for two outcomes the
proposal of a live coordinator is valid whatever J holds, and l prepares for a second outcome would need a live one.
Stabilization at any moment while no live arbiter is past view g. After it every message is consumed within beta ticks
of every live clock. Target: first view v>g with live coordinator and v*tau>4*beta (or `force`)."""
import sys
def run(m,l,beta,tau,turn,g,force=None,cap=4*10**7):
    k=m-l; live=range(l); need=k+1
    co=lambda v:turn[(v-1)%m]
    tgt=force or next(v for v in range(max(2,g+1),99) if co(v)<l and v*tau>4*beta)
    # arbiter: view,ticks,running,heard(tuple per live),news(frozenset),prop,prep votes(frozenset),prepared,accepted
    # message: (to,frm,kind,view,extra,ages)
    def norm(st):
        gst,A,M=st
        return gst,A,frozenset(x for x in M if x[3]>=A[x[0]][0])
    def send(M,frm,kind,v,extra=()):
        return M|{(j,frm,kind,v,extra,(0,)*l) for j in live if j!=frm}
    def settle(gst,A,M,i):
        """forced acts of i, then every optional use of the others' statements is a separate move"""
        A=list(A)
        while True:
            v,t,r,h,new,prop,votes,pd,ac=A[i]
            hs=sorted(h,reverse=True)
            if need<=l and hs[need-1]>v:
                A[i],M=enter(A[i],M,i,hs[need-1]); continue
            here=[x for x in live if h[x]>=v]
            if not r and len(here)>=l:
                A[i]=(v,t,True,h,new,prop,votes,pd,ac); M=send(M,i,"S",v,h); continue
            if v>1 and co(v)==i and not prop and len(new)>=l:
                A[i]=(v,t,r,h,new,True,votes,pd,ac); M=send(M,i,"P",v); continue
            if prop and not pd:
                A[i]=(v,t,r,h,new,prop,votes|{i},True,ac); M=send(M,i,"V",v); continue
            if not ac and len(votes)>=l:
                A[i]=(v,t,r,h,new,prop,votes,pd,True); M=send(M,i,"A",v); continue
            return norm((gst,tuple(A),M))
    def enter(a,M,i,w):
        h=list(a[3]); h[i]=w
        return (w,0,False,tuple(h),frozenset({i}),False,frozenset(),False,False),send(M,i,"N",w)
    A0=tuple((1,0,True,(1,)*l,frozenset(),False,frozenset(),False,False) for _ in live)
    todo=[norm((False,A0,frozenset()))]; seen=set(todo); fail=None; stuck=0; early=0
    while todo:
        s=todo.pop(); gst,A,M=s; out=[]
        if gst and all(a[0]==tgt and a[8] for a in A): continue           # success
        if not gst and max(a[0] for a in A)>g: continue
        if any(a[0]>tgt for a in A):
            fail=s; break
        if not gst: 
            if max(a[0] for a in A)<=g: out.append(norm((True,A,frozenset(x[:5]+((0,)*l,) for x in M))))
        prog=False
        for x in M:                                                         # deliver
            j,f,kd,v,ex,ag=x; a=A[j]; h=list(a[3]); h[f]=max(h[f],v)
            if kd=="S":
                for y in live: h[y]=max(h[y],ex[y]) if y!=j else h[y]
            M2=M-{x}; a=(a[0],a[1],a[2],tuple(h))+a[4:]
            if kd=="S" and v>a[0]: a,M2=enter(a,M2,j,v)     # it shows l>=m-l+1 statements of views >= v
            B=list(A); B[j]=a
            if v==a[0]:
                vw,t,r,hh,new,prop,votes,pd,ac=a
                if kd=="N": new=new|{f}
                if kd=="P": prop=True
                if kd=="V": votes=votes|{f}
                B[j]=(vw,t,r,hh,new,prop,votes,pd,ac)
            elif v>a[0] and kd!="S":
                # kept until j enters: leave it in the channel as already consumed knowledge
                a2=B[j]; key=("K",f,kd,v)
                B[j]=a2
                M2=M2|{(j,f,kd+"k",v,ex,(-99,)*l)} if kd in "NPV" else M2
            st=settle(gst,B,M2,j); st=unkeep(st,j,settle)
            if kd[-1]!="k": out.append(st); prog=True
        for i in live:
            a=A[i]
            if not gst or all(x[5][i]<beta for x in M):                     # tick
                M2=frozenset(x if x[2][-1]=="k" or not gst else x[:5]+(tuple(q+(y==i) for y,q in enumerate(x[5])),) for x in M)
                if a[2]:
                    B=list(A)
                    if a[1]+1>=a[0]*tau: B[i],M2=enter(a,M2,i,a[0]+1)
                    else: B[i]=(a[0],a[1]+1)+a[2:]
                    st=settle(gst,B,M2,i); out.append(unkeep(st,i,settle)); prog=True
                elif M2!=M: out.append((gst,A,M2))
            if k:
                v=a[0]                                                      # the others help
                for w in range(v+1,max(a[3])+1):
                    B=list(A); B[i],M2=enter(a,M,i,w); out.append(unkeep(settle(gst,B,M2,i),i,settle))
                B=list(A)
                if not a[2] and sum(y>=v for y in a[3])+k>=l:
                    B[i]=(v,a[1],True)+a[3:]; out.append(unkeep(settle(gst,B,send(M,i,"S",v,a[3]),i),i,settle)); B=list(A)
                if v>1 and co(v)==i and not a[5] and len(a[4])+k>=l:
                    B[i]=a[:5]+(True,)+a[6:]; out.append(unkeep(settle(gst,B,send(M,i,"P",v),i),i,settle)); B=list(A)
                if v==1 and co(v)==i and not a[5]: pass
                if co(v)>=l and not a[5]:
                    B[i]=a[:5]+(True,)+a[6:]; out.append(unkeep(settle(gst,B,M,i),i,settle)); B=list(A)
                if not a[8] and len(a[6])+k>=l and a[7]:
                    B[i]=a[:8]+(True,); out.append(unkeep(settle(gst,B,send(M,i,"A",v),i),i,settle))
            if a[0]==1 and co(1)==i and not a[5]:                             # view 1: proposal at any time
                B=list(A); B[i]=a[:5]+(True,)+a[6:]; out.append(unkeep(settle(gst,B,send(M,i,"P",1),i),i,settle))
        if gst and not prog and not any(a[2] for a in A): stuck+=1
        for t in out:
            if t not in seen: seen.add(t); todo.append(t)
        if len(seen)>cap: return tgt,len(seen),"CAP",stuck
    return tgt,len(seen),("LEFT BEFORE ALL ACCEPTED" if fail else "all accept"),stuck
def unkeep(st,j,settle):
    """kept statements of the view that j is now in are acted on"""
    while True:
        gst,A,M=st; a=A[j]
        ks=[x for x in M if x[0]==j and x[2][-1]=="k" and x[3]==a[0]]
        if not ks: return st
        x=ks[0]; vw,t,r,h,new,prop,votes,pd,ac=a
        if x[2]=="Nk": new=new|{x[1]}
        if x[2]=="Pk": prop=True
        if x[2]=="Vk": votes=votes|{x[1]}
        B=list(A); B[j]=(vw,t,r,h,new,prop,votes,pd,ac)
        st=settle(gst,B,M-{x},j)
if __name__=="__main__":
    from itertools import permutations
    def go(m,l,beta,tau,g,force=None):
        for turn in permutations(range(m)):
            if turn[0]!=0 and l==m: continue
            r=run(m,l,beta,tau,turn,g,force); print(f"m={m} l={l} beta={beta} tau={tau} coordinators {turn} stabilizes by view {g}: target view {r[0]}, {r[1]} states, {r[2]}, stuck {r[3]}",flush=True)
    a=[int(x) for x in sys.argv[1:]]
    go(*a)
```

### `planted.py`

```python
"""One participant, one object, lanes T,U on version 1 (V on 2), exit allowed, honest roster, EVERY inherited state.
Any final certificate is available (arbiters unsafe). Does the honest chain ever hold a contradictory pair?"""
from itertools import product
from collections import deque
VER={"T":1,"U":1,"V":2}; L=("T","U","V"); C,F="c","f"
def contra(said):
    for t in L:
        ins={o for k,a,o in said if k=="In" and a==t}
        if len(ins)>1: return "In/In"
        if ins and ("Out",t,"") in said: return "Out/In"
        ex={o for k,a,o in said if k=="Ex" and a==t}
        if ins and ex: return "In/Exited"
    if ("Lk","T","") in said and ("Lk","U","") in said: return "Locked/Locked"
def run(write="overwrite",skip=False,effect="fixed",vercheck=False,readobj=False):
    par={}; q=deque()
    for ver,lock,fr,c1,c2,ref in product((0,1,2,3),(None,"T","U","V"),(0,1),(None,"T","U","op"),(None,"V","op"),product((0,1),repeat=2)):
        r=frozenset(t for t,b in zip(("T","U"),ref) if b)
        s=(ver,lock,fr,c1,c2,r,1,frozenset()); par[s]=None; q.append(s)
    n0=len(par); bad={}; 
    def cons(s,v,t):
        c={1:s[3],2:s[4]}
        if v in c:
            if c[v] is not None and c[v]!=t:
                if write=="keep": return c[1],c[2]
                if write=="absent": return None
            elif c[v]==t and write=="absent": return None
            c[v]=t
        return c[1],c[2]
    while q:
        s=q.popleft(); ver,lock,fr,c1,c2,ref,low,said=s
        b=contra(said)
        if b: bad.setdefault(b,s); continue
        out=[]
        def add(l,**k):
            d=dict(ver=ver,lock=lock,fr=fr,c1=c1,c2=c2,ref=ref,low=low,said=said); d.update(k); out.append((l,tuple(d.values())))
        if low: add("last height",low=0)
        if lock is None and ver<3:
            c=cons(s,ver,"op")
            if c: add("other operation",ver=ver+1,c1=c[0],c2=c[1])
        for t in L:
            v=VER[t]; eff=v+1 if effect=="fixed" else ver+1
            if lock is None and ver==v and low and t not in ref: add("Lock "+t,lock=t,fr=0,said=said|{("Lk",t,"")})
            vok=ver==v or not vercheck
            if lock==t and vok and not fr and t not in ref:
                for o in(C,F):
                    c=cons(s,v,t)
                    if c: add(f"Apply {t} {o}",ver=eff,lock=None,c1=c[0],c2=c[1],said=said|{("In",t,o)})
            if lock is None and ver==v and low and t not in ref:
                c=cons(s,v,t)
                if c: add(f"Apply {t} f on free",ver=ver+1,c1=c[0],c2=c[1],said=said|{("In",t,F)})
            if lock==t and vok and fr:
                for o in(C,F):
                    c=cons(s,v,t)
                    if c: add(f"Exit {t} {o}",ver=eff,lock=None,fr=0,c1=c[0],c2=c[1],said=said|{("Ex",t,o)})
            cv={1:c1,2:c2}[v]
            if lock==t: add("Freeze "+t,fr=1,said=said|{("Out",t,"")})
            elif cv!=t:
                asgood = cv is not None if not readobj else ver>v
                add("Freeze(refuse) "+t,ref=ref if (skip and asgood) else ref|{t},said=said|{("Out",t,"")})
        for l,u in out:
            if u not in par: par[u]=(s,l); q.append(u)
    print(f"consumed write={write}, no refusal kept if version already consumed={skip}{' (read off the object)' if readobj else ''}, effect={effect}, Apply checks version={vercheck}: {n0} inherited, {len(par)} states; pairs: {sorted(bad) or 'none'}")
    for b,s in sorted(bad.items()):
        p=[]
        while par[s]: s,l=par[s]; p.append(l)
        print("    ",b,"from",dict(zip(("ver","lock","frozen","cons1","cons2","refused"),(*s[:5],sorted(s[5])))),"->",p[::-1])
for kw in({},{"write":"absent"},{"write":"keep"},{"skip":True},{"skip":True,"readobj":True},{"effect":"plus1"},{"effect":"plus1","vercheck":True}): run(**kw)
```

### `across.py`

```python
"""Evidence across rosters for R_1. Three epochs of 1..2 blocks, blocks in {-,c,f}; a closing digest = (chain so far, claimed record of T).
Every roster honest or unsafe; an unsafe one closes with any blocks and any claimed record and may certify one more digest beside the closing one.
Judge: sees two certificates (commit, fail), the closing digests, block paths and the record of T under each closing digest. No re-execution."""
from itertools import product
blk=[b for n in(1,2) for b in product("-cf",repeat=n)]
def valid(rec,h,bs,d):
    for b in bs:
        if b=="c" and (rec or h>=d): return None
        if b=="f" and (rec or h<d): return None
        rec=rec or b=="c"; h+=1
    return rec
cases=framed=missed=paper=0; third=0
for d in(1,2,3,4):
  for honest in product((0,1),repeat=3):
    def walk(e,chain,rec,cl):
        if e==3: yield cl; return
        for bs in blk:
            v=valid(rec,len(chain),bs,d)
            if honest[e]:
                if v is not None: yield from walk(e+1,chain+bs,v,cl+[(chain+bs,v)])
            else:
                for r in(False,True): yield from walk(e+1,chain+bs,r,cl+[(chain+bs,r)])
    for cl in walk(0,(),False,[]):
        start=[0]+[len(c) for c,_ in cl]
        # receipts: (epoch, digest chain, height) of statements made in that epoch
        rc={"c":[],"f":[]}
        for e in range(3):
            pre=cl[e-1][0] if e else ()
            ds=[cl[e][0]]+([] if honest[e] else [pre+bs for bs in blk])
            for D in set(ds):
                for h in range(start[e],len(D)):
                    if D[h] in"cf": rc[D[h]].append((e,D,h))
        for (e,D,h),(g,G,k) in product(rc["c"],rc["f"]):
            cases+=1; out=set()
            for (a,X,i) in((e,D,h),(g,G,k)):          # against the closing digest of its epoch
                H=cl[a][0]
                if X!=H[:len(X)]: out.add(a)            # two digests of one roster, not on one chain (or past the closing)
            fork=bool(out)
            if e==g: out.add(e)                       # Lemma 2
            elif not out:
                if g<e: out.add(e) if h>=d else out.add(g)   # a commit at height >= d, or a fail below d
                else:
                    for a in range(e,g):
                        if not cl[a][1]: out.add(a); break    # record of T missing under this closing digest
                    else: out.add(g)
                    if honest[g]: third+=1            # the later roster did NOT contradict its inherited state
            framed+=any(honest[a] for a in out); missed+=not out
print(cases,"pairs; honest roster convicted",framed,"; nobody convicted",missed,"; commit on the inherited chain, fail by an HONEST later roster:",third)
```

