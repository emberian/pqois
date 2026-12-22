# Third reader: the text written after the first two reports

22 December 2026, on `main.tex` at commit a3d5795. Line numbers are lines of `main.tex`. I formed my view before opening the two
earlier reports. Nothing here has been applied to the paper.

## Verdicts

| Item | Verdict |
|---|---|
| 1. Lemma 2 | **Correct** as an abstract statement. Its use needs repairs 1a to 1d; 1a is a **gap** in Theorem 10(iii) |
| 2. Proposition 21, the fence | **Correct**, once "true anchor" is defined. But the rule at l. 372 lets a stranger supply a false anchor: **wrong**, repair 2a |
| 3. Theorem 12, termination | **Correct** for every (m, l, s) on the bound, with one clause to add for ties (3a) |
| 4a. Fail on a free object | **Correct**. The remark on reuse by a joint owner (l. 928) needs both holders safe (4a) |
| 4b. Keeping refusals | Safety and liveness **correct**. The storage and the right to freeze can be abused: repairs 4b, 4c |

Two findings matter most. Both concern following an instance across a change of roster, and neither is in the earlier reports.
- **2a.** With every instance safe, a stranger's record can poison what a participant believes about an arbiter, and agreement fails.
- **1a.** The threshold in F is a number. After a roster grows, that number can be far below the new quorum.

## 1. Lemma 2 (l. 190 to 221)

**The proof is right.** An honest signer of both certificates signed two digests in one epoch, one extends the other by (F2), it executed all
blocks of the epoch in the longer one by (F1), and both statements are in those blocks. The restriction to statements made in the epoch is needed.
If the two certificates carry different closing digests H, no honest member signed both, by (F4).

**The pairs of l. 355 to 364 and l. 1161** are contradictory from any state in which a dictionary answers one way per key (see 1c).

**Each use of the lemma:**

| Use | Still convicts f + 1? |
|---|---|
| Theorem 10(iii) | Yes when the two statements were made in one epoch and κ is at least that roster's quorum: 1a, 1b |
| Theorem 13(b) | Yes. "Within one epoch" must mean that the locks are *made* in it, not only certified in it |
| Theorem 15 | Yes, for each holder, under its "of one roster" clause; 1a applies |
| Proposition 18 | Yes. Its execution should say that commit and fail fall in one epoch |
| Theorem 22(b) | Yes, for `Out` and `In` made in one epoch; 1a applies |
| Two hand-offs of one epoch | Only if they name different rosters: 1d |

**1a. The threshold does not follow the roster (l. 274, 276, 370, 571). Gap.** F fixes a number κ_i ≥ q_i, and l. 370 asks for κ_X signers in
whatever epoch is reached. Theorem 10(iii) then uses 2κ_i − n_i ≥ f_i + 1, which holds only for the roster at the anchor.

> R has 31 members and κ = 21. It hands off to a roster of 100, with f = 33 and quorum 67. Twenty-one corrupt members are well within
> f, and they alone produce receipts for commit and for fail that every verifier of the lane counts. Two such certificates need not share a signer.

The theorems are not contradicted, because "safe at κ" (l. 167) is then false. But an instance that is safe by its own standard breaks the lane and nobody
need be convicted. In the other direction, κ = 67 and a new roster of 31, no receipt is ever possible and the lane blocks with everybody safe and live.
*Repair:* F fixes a rule and not a number, for example κ(e) = q(e) + a margin capped at n(e), where the hand-off statement names n(e) and q(e). State (V1), (V2) and
Theorem 10(iii) with κ(e). A participant that is also an arbiter keeps one rule for both roles.

**1b. The evidence is not always in place (l. 1058, 577).** The first clause of (V2) accepts, under a certificate of epoch e', a statement made in an earlier epoch e. The
receipt on the participant's chain is then not "of one roster". Evidence exists: the participant recorded the hand-off of e, and that receipt with a
path to H_e is a receipt of roster e (l. 1064). But the path to H_e has to be fetched from somebody.
*Repair:* restrict the first clause to statements made after H_{e-1}. Older ones go by the second clause. Nothing is lost, since such a path always exists.

**1c. What the judge needs, and a condition on inherited state (l. 207, 217, 1039).**
- "Which the heights show" needs the height at which the epoch began. The judge must get it from the digest H *in the two certificates*, not from a hand-off receipt that somebody
  supplies: an unsafe predecessor can sign several hand-offs at different heights, and a boundary taken from the wrong one convicts honest members. *Repair:* the judge also gets a proof, against H, that
  neither statement is in chain(H). A height must be a position in the chain, not a label that a roster can write.
- "From whatever state it starts" is false for some authenticated dictionaries. Take a sorted dictionary of linked leaves, and let an unsafe roster
  hand over a root with the overlapping leaves 10→50 and 20→60. The next, honest roster orders Commit(T) with key 30 and splits the first leaf. The second leaf still
  proves that 30 is absent. At the deadline the same roster orders Fail(T), and its honest members are convicted. *Repair:* require a dictionary in which the key alone fixes the position of the
  entry, such as a sparse Merkle tree. After an insertion no path for that key shows it absent. Or let the incoming roster check the dictionary.

With 1c in place I find no execution in which an honest member with durable records is convicted. A member misled into a false H is bound to it for that epoch, and it signs under one H only.

**1d. A missing pair (l. 358, 364).** An unsafe roster can hand off twice *to the same* roster, at two digests: one chain contains Commit(T), the other does not. The two hand-off
statements are then equal, and the list convicts nobody. *Repair:* two hand-off receipts of one epoch with different digests convict every member that signed both, whichever
roster they name. Proof: an honest member's two digests extend each other, the hand-off is in the last block of each by (F3), so they are equal.

## 2. The fence (l. 1044 to 1139)

**The proof is right.** At the later of two moments of counting, the roster is safe and both certificates exist, so they share a member that is honest at that moment. It
signed for the one recorded H_{e-1}, and (F4), (F1), (F2) put both digests on one valid chain. (F3) makes the closing digest unique.

**The three attacks asked for:**
- *A retired roster corrupted afterwards.* It can only address verifiers that still have its epoch as newest, and then the hypothesis forbids the corruption.
- *A joining member with an old anchor.* It signs under a false H. No verifier that recorded the true one counts that, and the member cannot sign under the true H later in the epoch. Cost: liveness, as the text says.
- *Two hand-offs of one epoch.* While a verifier follows the epoch, both would share an honest signer, which signs one closing digest. After that nobody counts the second.

**2a. "It starts from its own record" (l. 372). Wrong as a rule.** The record is per instance and not per lane, and anyone can found a lane.

> Mallory founds a lane with an object of their own at I_1. Its record names the arbiter R with a false anchor: epoch 100 and a roster of Mallory's. That roster hands off to epoch 101, and I_1 records it.
> Alice and Bo now run a lane on I_1 and I_2 with R, anchored truly at epoch 3. I_1 has "already recorded a later epoch of R than the anchor's" and starts from 101. Mallory's roster certifies Fail(T) to I_1, while R commits and I_2 applies commit.

Every instance is safe at all times. With m arbiters the attacker does this for each. A forged lock receipt works the same way. Proposition 21 is not contradicted,
because it assumes true anchors, but the protocol does not provide them. (The first report recommended the sentence, without this case.)
*Repair:* keep what is recorded per anchor. Use a later record only if it was reached *from F's anchor*: the stored sequence of hand-offs contains the anchor's epoch with the same roster and the same closing digest,
and every step was counted at a threshold no lower than F's rule asks.

**2b. The anchor (l. 273, 1055, 1098).** F's anchor is "an epoch and a certified digest", but (V1) needs the roster and H_{e-1}. Say that the anchor contains or fixes both. "True" should be defined, since the
induction uses it at l. 1106: the roster and closing digest are those of the hand-off that roster e − 1 certified while it was safe, and chain(H_{e-1}) is valid.

## 3. Theorem 12, termination (l. 744 to 787)

**The proof is right for every m/2 < l ≤ m**, whatever the other m − l arbiters do. The points I checked:
- A set of m − l + 1 contains a live arbiter, so unsafe ones alone move nobody. The first live arbiter to leave a view therefore timed out in it.
- l ≥ m − l + 1 is exactly l > m/2, so one `Started` brings every live arbiter into the view.
- Four delays are the right count, and vτ > 4β is the exact condition for l < m (table below).
- s plays no part in termination. With m − l unsafe arbiters and s > l, as in (3, 2, 3), agreement is not claimed and an outcome is still reached.

**3a. Ties (l. 737).** "The outcome of *the* prepared certificate of the highest view in J" assumes there is one outcome. When 2l − m or more arbiters are unsafe there can be two. With m = 3, l = 2, an unsafe coordinator proposes commit to
A and fail to B and prepares both. A and B accept different outcomes in that view and report them. From then on, if the third is silent, every J is {A, B} with a tie. If an arbiter rejects a
proposal from a J with a tie, no view ever succeeds, against the last sentence of the theorem. *Repair:* "o is the outcome of *a* prepared certificate of the highest view in J, and any such o is valid." Agreement is untouched, since under its hypothesis there are no ties.

**3b. Wording.** An arbiter keeps statements of views it has not entered and acts on them on entering; otherwise a proposal that overtakes a `Started` is lost. The timer counts only ticks after it starts, as written: counting earlier ticks of the same view makes late views fail in my simulation.

## 4. Fail on a free object; refusals

**4a. Table 1, third row, and l. 922 to 931.** The rule is right for an object with one holder. A stranger cannot use it, an old record cannot use it from a_j on, and an object locked for another lane is
not touched. Before a_j a counterparty can cancel another record that the owner signed for the same version; the owner chose that by signing twice. No deadlock: a lock taken below a_j ends by the second row, which has no height.
For joint holding the exception is needed and enough when both holders are safe. *One sentence is too strong* (l. 928): "neither can, and the owner can safely sign another operation" needs **both** holders safe. An unsafe I can certify Locked(T, x, v) after both heights; with
the fail certificate, E then moves x on and the new operation is dead. No false history results, so Theorem 15 stands. *Repair:* add "if both holders are safe; otherwise an unsafe holder can still cancel it".

**4b. Refusals are state that anyone can fill (l. 1151, 1171, 1506).** To drop a refusal at a_j or once v_j has passed is safe: from then on T can neither lock nor apply, and a repeated `Freeze` gives `Out` again. But F chooses v_j and a_j. Anyone can sign records that name an object of their own
with both values far away, freeze each, and leave a hash in the lock table that is never dropped. Section 7.3 says such records must not grow in the state, and its list of dictionaries (l. 1037 to 1039) omits refusals. *Repair:* a dictionary of refusals by lane, or refuse a record whose a_j is too far
ahead, as is done for deadlines (l. 334). The second needs an answer for `Freeze` on such a record: `Out(T)`, with `Lock` barred by the same test for ever. The dictionary is simpler.

**4c. Who may freeze (l. 1150).** "The owner of x_j" can be somebody who never signed F. If v_j lies ahead, the present owner is not the one F names, and can force `Out(T)` on a lane between others.
*Repair:* "asked by the owner that F names for x_j".

I found no deadlock of a safe and live system in either rule, given that a jointly held object never allows the exit (l. 934). That should be part of "F is well formed".

## Checks

My own code, none of the author's functions. The first three programs are at the end.

| Check | Result |
|---|---|
| `onview.py`: one view with a live coordinator, **every** schedule and every action of the others, m = 3, 4, 5 and all l > m/2, β = 1 (also 2 for l ≤ 3) | The first live arbiter to leave can have counted at most 4β ticks while another has not accepted; exactly 4β for l < m, 3β for l = m. So vτ > 4β suffices, and vτ = 4β does not when l < m |
| `full.py`: the whole protocol, message by message, m = 3, 4, 5 and all l > m/2, others slow or unsafe (forged views, equivocation, false reports), three schedulers, 825 runs to view 41, β = 2, τ = 1 | All 20,593 late views with a live coordinator ended with every live arbiter accepting one outcome. It samples schedules |
| `full.py`, one unsafe arbiter of three, 200 runs each | Any tied outcome valid: 0 late views missed. Ties rejected: 10 missed. That it can last for ever is the argument in 3a, not a run |
| `fence.py`: single members, 4 epochs, rosters of 4, late corruption, joining members from any true anchor, 20,000 random runs each | H checked: 0 runs with two chains, though a joining member was misled in 1,221. H not checked: 139. An honest member convicted: 0 in both |
| Joint holding with a later operation on the version, complete (60, 60 and 49 states) | Both safe: copies agree, nothing cancelled, nobody locked for ever. Without the exception: copies part. One holder unsafe: the later operation can be cancelled |
| The dictionary of 1c, by hand and in five lines | After the honest insertion of 30, it is present and the leaf 20→60 proves it absent |

2a, 1a, 1b, 1d, 4b and 4c are arguments from the text and not model runs. `roster.py` cannot show 2a, because it starts every follower from a true anchor.

## Code

### `onview.py`

```python
"""One view v with a live coordinator, exhaustively. L is the live arbiter that leaves v first; its timer starts at tick 0.
Only L's clock matters: the others may tick as slowly as they like. A pending message carries L's ticks since it was
certified and must be consumed before that exceeds B. The h = m-l other arbiters add any statement at any moment.
Result: the largest tick count of L at which some live arbiter J has still not accepted. The proof needs this <= 4B."""
import sys
def worst(m,l,c,J,B):
    h=m-l; N=range(l); NO,DONE=-1,99          # message: NO=not certified, 0..B pending, DONE consumed
    # state: ticks, inv, new[i->c], started[L->i], prop[c->i], prep[i->J], acc ; L=0
    init=[]
    for mask in range(1<<(l-1)):
        inv=tuple([True]+[bool(mask>>i&1) for i in range(l-1)])
        if sum(inv)+h<l: continue              # L's timer needs statements of l arbiters
        new=tuple(DONE if i==c and inv[i] else (0 if inv[i] else NO) for i in N)
        init.append((0,inv,new,tuple(DONE if i==0 else 0 for i in N),(NO,)*l,(NO,)*l,False))
    seen=set(init); st=list(init); best=-1
    def put(t,i,x): return t[:i]+(x,)+t[i+1:]
    while st:
        s=st.pop(); T,inv,new,sta,pro,pre,acc=s
        if acc: continue
        best=max(best,T); out=[]
        def enter(inv,new,i):
            return (inv,new) if inv[i] else (put(inv,i,True),put(new,i,DONE if i==c else 0))
        def settle(inv,new,sta,pro,pre):
            """what a live arbiter must do at once"""
            if inv[c] and pro[c]==NO and sum(x==DONE for x in new)>=l:
                pro=tuple(DONE if i==c else 0 for i in N)
            pre=tuple((DONE if i==J else 0) if pre[i]==NO and inv[i] and pro[i]==DONE else pre[i] for i in N)
            return (T,inv,new,sta,pro,pre,inv[J] and sum(x==DONE for x in pre)>=l)
        for i in N:
            if 0<=new[i]<=B: 
                a,b=enter(inv,put(new,i,DONE),c); out.append(settle(a,b,sta,pro,pre))
            if 0<=sta[i]<=B:
                a,b=enter(inv,new,i); out.append(settle(a,b,put(sta,i,DONE),pro,pre))
            if 0<=pro[i]<=B:
                a,b=enter(inv,new,i); out.append(settle(a,b,sta,put(pro,i,DONE),pre))
            if 0<=pre[i]<=B: 
                out.append(settle(inv,new,sta,pro,put(pre,i,DONE)))
            if not inv[i] and h:                # L is in v; h others complete m-l+1
                a,b=enter(inv,new,i); out.append(settle(a,b,sta,pro,pre))
        k=sum(x==DONE for x in new)             # J with statements of the others
        if inv[c] and pro[c]==NO and k+h>=l:
            out.append(settle(inv,new,sta,tuple(DONE if i==c else 0 for i in N),pre))
        if inv[J] and sum(x==DONE for x in pre)+h>=l: out.append((T,inv,new,sta,pro,pre,True))
        if all(x!=B for t in (new,sta,pro,pre) for x in t):
            f=lambda t: tuple(x+1 if 0<=x<B else x for x in t)
            out.append((T+1,inv,f(new),f(sta),f(pro),f(pre),acc))
        for t in out:
            if t not in seen: seen.add(t); st.append(t)
    return best,len(seen)
for m in (3,4,5):
    for l in range(m//2+1,m+1):
        for B in ((1,2) if l<=3 else (1,)):
            r=[worst(m,l,c,J,B) for c in (0,1) for J in sorted({0,1,min(2,l-1)})]
            print(f"m={m} l={l} beta={B}: latest tick without all accepts {max(x[0] for x in r)} (4*beta={4*B}); {sum(x[1] for x in r)} states",flush=True)
```

### `full.py`

```python
"""The whole view protocol, message by message, with hostile schedules. live = 0..l-1. The others are 'slow' (safe, neither
live nor dead) or 'unsafe' (forge any statement of their own, equivocate as coordinators, report any certificate that verifies).
No clock may tick more than B times while a statement of a live arbiter waits for a live one. After GST, every view v with a live
coordinator, first started after GST and v*TAU > 4B, must end with all live arbiters accepting: that is asserted (claim iii).
tie: 'any' = any outcome with a highest certificate in J is a valid proposal; 'unique' = there must be just one."""
import random,sys
B,TAU=2,1
def coord(v,perm): return perm[(v-1)%len(perm)]
class A:
    def __init__(s,i): s.i=i; s.v=1; s.t=0; s.run=True; s.acc=None; s.heard={}; s.new={}; s.pro={}; s.prep={}; s.did=set(); s.accd={}
class Sim:
    def __init__(s,m,l,mode,pol,seed,tie='any',gst=0):
        s.r=random.Random(seed); s.m,s.l,s.mode,s.pol,s.tie=m,l,mode,pol,tie
        s.perm=list(range(m)); s.r.shuffle(s.perm); s.a=[A(i) for i in range(m)]; s.pend=[]; s.held=[]; s.first={}; s.gst=gst; s.now=0
        s.allprep={}                      # every prepare ever, for what an unsafe one may report
        s.need=m-l+1
        for i in s.good(): s.act(s.a[i])
    def good(s): return range(s.m if s.mode=='slow' else s.l)
    def say(s,x,st):
        if st in x.did: return
        x.did.add(st)
        if st[0]=='prep': s.allprep.setdefault(st[1:],set()).add(x.i)
        s.take(x,x.i,st)
        for j in s.good():
            if j==x.i: continue
            if x.i<s.l and j<s.l: s.pend.append([x.i,j,st,[0]*s.l])
            elif j<s.l: s.held.append((x.i,j,st))
            else: s.take(s.a[j],x.i,st)   # a slow one is fed at once: it can run ahead
    def take(s,x,frm,st):
        k,v=st[0],st[1]
        x.heard[frm]=max(v,x.heard.get(frm,1))
        if k=='start':
            for a,u in st[2]: x.heard[a]=max(u,x.heard.get(a,1))
        if k=='new': x.new.setdefault(v,{}).setdefault(frm,st[2])
        if k=='pro' and frm==coord(v,s.perm):
            for a,_ in st[3]: x.heard[a]=max(v,x.heard.get(a,1))
            if s.valid(v,st[2],st[3]): x.pro.setdefault(v,st[2])
        if k=='prep': x.prep.setdefault((v,st[2]),set()).add(frm)
    def valid(s,v,o,J):
        if v==1: return True
        if len({a for a,_ in J})<s.l: return False
        P=[p for _,p in J if p]
        if not P: return True
        top=max(p[0] for p in P); O={p[1] for p in P if p[0]==top}
        return O=={o} if s.tie=='unique' else o in O
    def enter(s,x,v): x.v=v; x.t=0; x.run=False; s.say(x,('new',v,x.acc))
    def act(s,x):
        while 1:
            hs=sorted(x.heard.values(),reverse=True)
            if len(hs)>=s.need and hs[s.need-1]>x.v: s.enter(x,hs[s.need-1]); continue
            v=x.v; up=tuple(sorted((a,u) for a,u in x.heard.items() if u>=v))
            if not x.run and len(up)>=s.l:
                x.run=True
                if x.i<s.l: s.first.setdefault(v,s.now)
                s.say(x,('start',v,up)); continue
            if coord(v,s.perm)==x.i and not any(d[:2]==('pro',v) for d in x.did):
                if v==1:
                    if x.t>=TAU or s.r.random()<.3: s.say(x,('pro',1,s.r.choice('cf'),())); continue
                elif len(x.new.get(v,()))>=s.l:
                    J=tuple(sorted(x.new[v].items())); P=[p for _,p in J if p]
                    o=max(P)[1] if P else s.r.choice('cf')
                    s.say(x,('pro',v,o,J)); continue
            if v in x.pro and not any(d[:2]==('prep',v) for d in x.did): s.say(x,('prep',v,x.pro[v])); continue
            for (u,o),w in x.prep.items():
                if u==v and len(w)>=s.l and v not in x.accd: x.accd[v]=o; x.acc=(v,o); s.say(x,('acc',v,o)); break
            else: return
    def deliver(s,k):
        f,j,st,_=s.pend.pop(k); s.take(s.a[j],f,st); s.act(s.a[j])
    def lie(s):
        r=s.r; x=s.a[r.randrange(s.l)]; b=r.randrange(s.l,s.m); v=max(1,x.v+r.choice((0,0,0,1,1,5)))
        certs=[k for k,w in s.allprep.items() if len(w)+s.m-s.l>=s.l and k[0]<v]
        k=r.randrange(4)
        if k==0: st=('new',v,r.choice(certs) if certs and r.random()<.7 else None)
        elif k==1: st=('prep',v,r.choice('cf'))
        elif k==2: st=('acc',v,r.choice('cf'))
        else:
            b=coord(v,s.perm)
            if b<s.l: return
            real=[(i,s_[2]) for i in range(s.l) for s_ in s.a[i].did if s_[:2]==('new',v)]
            J=tuple(real[:s.l])+tuple((c,r.choice(certs) if certs else None) for c in range(s.l,s.m))
            st=('pro',v,'cf'[x.i%2],J)
        s.take(x,b,st); s.act(x)
        if st[0]=='pro' and r.random()<.8: s.take(x,b,('prep',v,st[2])); s.act(x)
    def step(s):
        s.now+=1; r=s.r; stable=s.now>=s.gst
        if s.mode=='unsafe' and r.random()<.35: s.lie()
        if s.held and r.random()<.3:
            if s.pol=='aimed':            # what makes somebody leave: the highest view first
                k=max(range(len(s.held)),key=lambda q:s.held[q][2][1])
            else: k=r.randrange(len(s.held))
            f,j,st=s.held.pop(k); s.take(s.a[j],f,st); s.act(s.a[j])
        if len(s.held)>400: s.held=s.held[-200:]
        if s.mode=='slow':
            for i in range(s.l,s.m):
                if s.a[i].v<max(x.v for x in s.a[:s.l])+4 and r.random()<.5: s.tick(s.a[i])
        c=[i for i in range(s.l) if not stable or all(p[3][i]<B for p in s.pend)]
        run=[i for i in c if s.a[i].run]
        if s.pol=='rand': go=r.random()<.5
        else: go=bool(run) or not s.pend
        if go and (run or c):
            i=max(run,key=lambda q:s.a[q].t-s.a[q].v*TAU) if run and s.pol!='rand' else r.choice(c)
            if stable:
                for p in s.pend: p[3][i]+=1
            s.tick(s.a[i])
        elif s.pend and stable:
            due=[k for k,p in enumerate(s.pend) if max(p[3])>=B] or range(len(s.pend))
            s.deliver(r.choice(list(due)))
        if s.now==s.gst:
            for p in s.pend: p[3]=[0]*s.l
    def tick(s,x):
        x.t+=x.run or x.v==1
        if x.run and x.t>=x.v*TAU: s.enter(x,x.v+1)
        s.act(x)
def go(m,l,mode,pol,seed,tie='any',gst=0,steps=40000,upto=40):
    s=Sim(m,l,mode,pol,seed,tie,gst); bad=0; good=0; low=0
    while s.now<steps and min(x.v for x in s.a[:l])<=upto: s.step()
    lo=min(x.v for x in s.a[:l])
    for v,t in s.first.items():
        if v>1 and t>s.gst and v<lo and coord(v,s.perm)<l and v*TAU>4*B:
            ok=all(v in x.accd for x in s.a[:l]) and len({x.accd[v] for x in s.a[:l]})==1
            good+=ok; bad+=not ok
    # agreement among accept quorums is claimed only with s=2(m-l)+1 safe
    fin={}
    for x in s.a[:l]:
        for v,o in x.accd.items(): fin.setdefault((v,o),set()).add(x.i)
    done={o for (v,o),w in fin.items() if len(w)>=l}
    return good,bad,lo,len(done)
if __name__=="__main__":
    for m in (3,4,5):
        for l in range(m//2+1,m+1):
            for mode in (('slow','unsafe') if l<m else ('slow',)):
                g=b=0; lo=99; none=0; n=0
                for pol in ('rand','aimed','fast'):
                    for seed in range(25):
                        x=go(m,l,mode,pol,seed,gst=random.Random(seed).choice((0,150))); g+=x[0]; b+=x[1]; lo=min(lo,x[2]); none+=x[3]==0; n+=1
                print(f"m={m} l={l} others {mode}: {n} runs, late views with a live coordinator: {g} accepted by all live, {b} not; lowest view reached {lo}; runs with no outcome {none}",flush=True)
    for tie in ('any','unique'):
        r=[go(3,2,'unsafe',p,seed,tie) for p in ('rand','aimed') for seed in range(100)]
        print(f"m=3 l=2 one unsafe, ties {tie}: views accepted {sum(x[0] for x in r)}, missed {sum(x[1] for x in r)}, runs with no outcome {sum(x[3]==0 for x in r)} of {len(r)}")
```

### `fence.py`

```python
"""Signer level, random play. Epochs 1..4, rosters of 4, kappa=3. A finality message = (epoch, H, chain); a chain is a tuple of
(epoch,label), closing blocks labelled 'X'+k. Honest members obey F1-F4 and sign only over what they follow; a joining member
follows hand-offs from an anchor at any earlier epoch. Hypothesis: at most 1 corrupt in roster e while a verifier's newest epoch
is e (rule 'ver'). bind=False drops the H check at followers. Violation: two verifiers count digests not on one chain."""
import random
from itertools import combinations
E=4;K=3
def play(seed,bind,steps=400):
    r=random.Random(seed); cor=set(); sig={}          # message -> set of (e,i)
    ver={v:(1,()) for v in 'VW'}                      # newest epoch, closing digest recorded
    fol={}                                            # honest member (e,i) -> its follower state
    last={}; counted=[]; honestpairs=0
    def cert(m,lo=K): return len(sig.get(m,()))>=lo
    def nb(e): return sum((e,i) in cor for i in range(4))
    def accept(st,m):
        e,H=st; return m[0]==e and (m[1]==H or not bind) and cert(m)
    for _ in range(steps):
        a=r.random()
        if a<.08:                                      # corrupt someone the hypothesis allows
            e,i=r.randint(1,E),r.randrange(4)
            if r.random()<.6: e=1 if r.random()<.6 else 2
            if nb(e)<1 or all(ver[v][0]!=e for v in ver) and all(ver[v][0]>e for v in ver): cor.add((e,i))
        elif a<.35:                                    # corrupt members sign anything
            e=r.randint(1,E); c=[x for x in cor if x[0]==e]
            if c:
                known=[m for m in sig if m[0]==e]
                Hs=[m[2] for m in sig if m[0]==e-1 and m[2] and m[2][-1][1][0]=='X'] or [((e-1,'Xz'),)]
                if known and r.random()<.7: m=r.choice(known)
                else:
                    H=() if e==1 else r.choice(Hs) if r.random()<.7 else ((e-1,'Xq'),)
                    m=(e,H,H+((e,r.choice(['a','b','Xa','Xb'])),))
                for x in c: sig.setdefault(m,set()).add(x)
        elif a<.75:                                    # an honest member acts
            e=r.randint(1,E); i=r.randrange(4)
            if (e,i) in cor: continue
            st=fol.get((e,i))
            if st is None:
                ok=[(1,())]
                ok+=[ver[v] for v in ver if ver[v][0]<=e]          # any true anchor
                st=r.choice(ok); fol[(e,i)]=st
            if st[0]<e:
                H=[m for m in sig if m[2][-1][1][0]=='X' and accept(st,m)]
                if H: fol[(e,i)]=(st[0]+1,r.choice(H)[2])
                continue
            H=st[1]; l=last.get((e,i),H)
            if l and l[-1][0]==e and l[-1][1][0]=='X': continue
            peers=[m for m in sig if m[0]==e and m[1]==H and m[2][:len(l)]==l and len(m[2])>len(l)]
            # inner agreement: follow a peer's longer chain, else extend (only if nobody honest is on another branch)
            if peers: d=r.choice(peers)[2]
            else: d=l+((e,r.choice(['a','b','Xa','Xb'])),)
            if any(b[1][0]=='X' for b in d[len(H):-1]): continue   # F3
            for m in [(e,H,d)]:
                sig.setdefault(m,set()).add((e,i)); last[(e,i)]=d
        else:
            v=r.choice('VW'); ms=[m for m in sig if accept(ver[v],m)]
            if ms:
                m=r.choice(ms); counted.append(m[2])
                nxt=m[0]+1
                if m[2][-1][1][0]=='X' and nxt<=E and nb(nxt)<=1: ver[v]=(nxt,m[2])
    bad=any(x[:len(y)]!=y and y[:len(x)]!=x for x,y in combinations(set(counted),2))
    # Lemma 2: common signers of conflicting certificates of one epoch are corrupt
    conv=False
    cs=[m for m in sig if cert(m)]
    for m,n in combinations(cs,2):
        if m[0]==n[0] and m[2][:len(n[2])]!=n[2] and n[2][:len(m[2])]!=m[2] and (sig[m]&sig[n])-cor: conv=True
    return bad,conv,max(ver[v][0] for v in ver),any(x[0]>1 and len([1 for i in range(4) if (x[0],i) in cor])<2 and f[1]!=ver['V'][1] and f[0]==ver['V'][0] for x,f in fol.items())
for bind in (True,False):
    R=[play(s,bind) for s in range(20000)]
    print(f"bind={bind}: {len(R)} runs; two chains {sum(x[0] for x in R)}; honest convicted {sum(x[1] for x in R)}; a verifier reached epoch 3+ in {sum(x[2]>=3 for x in R)}; a misled joiner in {sum(x[3] for x in R)}")
```
