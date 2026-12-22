# Second reader: "Who Must Be Safe for an Atomic Step?" (draft v0.1.0)

22 December 2026, on `main.tex` at commit 48d7968. Line numbers are lines of `main.tex`. I formed a view of each proof
before opening `REFEREE.md`. Nothing here has been applied to the paper.

## Summary

The agreement, validity, evidence and counting results hold. Five things need work, in this order:

1. **Theorem 12: the termination half is false as written.** Two gaps in the model of Section 5 and one weak rule in the
   protocol. With the repair below the theorem holds, and in a stronger form that matches the prior work. Agreement is correct.
2. **Table 1: a fail certificate on a free object can be abused.** As written, a stranger can make one for any object. With the
   owner's signature checked, an expired record can still cancel later operations, and it can destroy a jointly held object.
3. **Section 11's lock table breaks Theorem 22.** It drops refusals too early, which breaks agreement with every instance safe.
4. **Theorem 12's points are already attained in the literature** (Lamport/PBFT, UpRight, Flexible BFT, and Theorem 1 of Tas, Tse
   and Wang). The paper credits them for the inequality only.
5. The abstract's bound on victims omits "within one epoch".

## Verdict per statement

| Statement | Verdict |
|---|---|
| Corollary 4 | Correct |
| Theorem 7 | Correct. Say that under the window rule it needs a current anchor |
| Theorem 10 | Correct for the lane's signers; Table 1 needs the repair below for (ii) to protect others |
| Theorem 11 | Correct with two repairs: the fair rule, and one clause of the remark after it |
| Theorem 12 | Agreement, V, NT: correct (one missing check). Termination: **wrong as written**, correct with the repair supplied |
| Theorem 13 | (a) and (b) correct; the bound in (b) is tight. The abstract overstates it |
| Proposition 14 | Correct; its record is not covered by "one root per deadline" |
| Theorem 15 | Correct. The rule that keeps the two copies together needs a repair |
| Propositions 16, 17, 18 | Correct |
| Proposition 19 | (a) correct. (b) correct once the relay and a live participant are assumed |
| Proposition 20 | Correct |
| Proposition 21 | Correct; "protected" must be defined per epoch. A simpler rule makes the wide hypothesis unnecessary |
| Theorem 22 | Correct as stated, (a) to (d). The storage rule in Section 11 (l. 1416) contradicts it |

## Theorem 12

**It is a real protocol**: single-shot PBFT with quorums of l. **Agreement is correct.** One check is missing (l. 719): a
`New(v, P)` must be valid only if P is of a view below v. The proof says "between v and v' − 1" (l. 743), and an unsafe
arbiter could show a P from a later view. Agreement survives even so (take the earliest wrong prepare in time in place of the
lowest view), but the induction as written does not cover it.

**Termination (l. 750) fails in the model of l. 615 to 626, in two ways.**

*Delivery is not consumption.* The tick clause bounds the ticks until a statement is *delivered*. A live instance only
"eventually consumes" what is delivered. Consumption can then lag without bound, the arbiters are asynchronous, and for l < m the
theorem contradicts Fischer, Lynch and Paterson. Repair: bound the ticks until it is *consumed*, on every instance's clock.
UpRight words its assumption this way ("processed within").

*An arbiter that is neither live nor dead.* The definitions allow an arbiter that keeps ticking and certifying but is not live, so
its statements reach others at any time or never. Step 5 lets one statement pull everybody into a higher view.

> m = 3, l = 2, all safe; A and B live, C as described. In each view that C coordinates, A and B tick slowly (the clause bounds
> ticks from above only) until C is three views ahead. In the next two views, coordinated by A and B, C's statement of the
> following view is delivered at once, and both leave before a proposal is accepted. Repeat.

IT_2 fails with every arbiter safe. `term.py` runs this message by message: no outcome in 30,000 rounds, at view 75. If every arbiter that
is not live is dead, step 5 as written is enough: the dead leave finitely many statements, and then the first live arbiter to
leave a view has timed out in it.

**Repair.** Replace step 5 by:

> 5'. An arbiter enters view w when it is shown statements of views ≥ w from m − l + 1 arbiters. It starts the timer of its view v
> once it is shown statements of views ≥ v from l arbiters, and certifies a statement that contains them. The timer of view 1 starts at
> once. After v times a fixed number of ticks on that timer it enters v + 1.

*Proof, for l arbiters safe and live and the other m − l arbitrary, unsafe ones included.* Let β bound the ticks of any clock between
a live arbiter's statement and its consumption by a live instance, and let the network be stable.
(i) Live arbiters pass every view: those in the lowest live view are shown l statements of views at least theirs, so their timers run out.
(ii) The first live arbiter to exceed view v timed out in v, because a set of m − l + 1 contains a live arbiter, which would have
exceeded v before. So some live arbiter starts the timer of v first, at a moment T_v, before any live arbiter exceeds v.
(iii) Since l ≥ m − l + 1, the forwarded set brings all live arbiters into v within one delay of T_v. Three more delays carry New,
Propose and Prepare, after which all l live arbiters certify Accept. The first to leave v does so after v times the fixed number of its own ticks counted from
T_v or later, and four delays are at most 4β ticks of its clock. So every late enough view with a live coordinator finishes. ∎

Agreement is untouched, since its proof allows any way of entering views.

**Against prior work.** With F = m − l and M = m − s the points are N ≥ 2F + M + 1.
- Lamport 2002: "The bounds in these theorems are tight. Castro and Liskov present an algorithm satisfying the bounds of the first
  theorem." His liveness asks for N − F non-faulty acceptors and lets the other F be malicious.
- UpRight orders with 2u + r + 1 nodes and is live with u failures, up to r of them by commission. That covers r ≤ u, not s = 1, l = m.
- Flexible BFT with q_r = q_c = l: safe below 2l − m faults, live with at most m − l Byzantine ones.
- Tas, Tse and Wang, Theorem 1: every (k, s, l) in exactly this region is achievable for overlay ledgers, with liveness from l live
  underlays whatever the rest do.

So attainment is known, for consensus and for ledgers. New here is only the transfer to commit: Λ as the justification of a
commit, and a fail that needs no participant. All four sources tolerate lying arbiters among the m − l; IT_l as defined (l. 639, "all
instances are safe") does not. The weak IT_l is right for the lower bound. For attainment use the strong form, which the repair gives.

*Suggested statement.* "Let m/2 < l ≤ m and s ≥ 2(m − l) + 1. There is a commit protocol that satisfies NT, V, AG_s and IT_l, the
last even if the m − l other arbiters are unsafe. For consensus this is known [Lamport; Castro-Liskov], and for ledgers [Tas et al., Theorem 1]."

## Theorem 11

The proof is correct in both cases (l > m/2 and l ≤ m/2). Two repairs.
- **The fair rule** (l. 657). An instance may certify several statements per event, so a rotation that delivers one statement per
  turn can build an unbounded backlog. The run then breaks the tick clause and IT_l says nothing about it. Say: in each round deliver every
  statement certified before the round, then one tick to each member.
- **The remark on lost statements** (l. 703 to 707) is right except for its last sentence. Exchange the sides when e_{j+1} is at a member of
  **G_1**, not at "P_1 or an arbiter outside Q". An arbiter of L_2 \ Q belongs to side 2; exchanging would start
  it from its history before the event, though it is safe and has consumed it.

## Theorem 13

(a) Correct. (b) The count is correct: by (F2) one honest member's certificates in an epoch lie on one valid chain, which holds one lock on
version v. So the honest signer sets are disjoint, each of size at least κ − b. The formula also gives 1 for a safe instance. If the lanes
use different thresholds, the same argument gives Σ(κ_a − b) ≤ n − b.

**Tight.** Split the honest members into ⌊(n−b)/(κ−b)⌋ groups of at least κ − b. Before stabilization no group hears another. A Byzantine
leader proposes to group a the block that locks x for T_a, and the b Byzantine members vote in every group. Each group with them has κ ≥ q
members, a quorum of any inner protocol with quorums of q, and each honest member decides one block, signs one digest and obeys (F1) and (F2). Every
T_a then has a valid lock receipt, its safe arbiter commits, and its other participants apply commit. So the hedge at l. 809 can become:
"the bound is reached with any inner protocol that decides on q votes".

**Abstract and contribution (iv)** (l. 69 to 72, 123 to 125) omit "within one epoch". An unsafe roster can hand off to several rosters, and
the count does not reach across them.

The remark on later versions (l. 1541) is right without the exit. With the exit and k ≥ 3 it can fail: a chain may record T_a as
failed on `Out` statements alone. Add "in lanes without the exit".

## Proposition 21

**The attack** at l. 1058 is real. My model finds it with joiners that start at any time from any true anchor: rosters 1 and 2 hand off, roster 1 is
corrupted, J3 starts at epoch 1 and records two false hand-offs, and a verifier at epoch 3 accepts what roster 3 then signs. **The
repaired rule stops it**, because J3 at epoch 1 is itself a reason for roster 1 to be safe. The induction holds.

Repair of wording: "protected" (l. 1042) must be relative to an epoch. A retired honest member of roster e is named by the hypothesis
for epochs before e and not while e is its newest. If it goes on following it can record a false epoch e + 1, so "all protected parties that record
epoch e + 1 record the same" is false for it. Read: *protected at e = safe verifiers and honest members of rosters later than e*. The proof uses no more.

**A better rule.** Put H_{e−1} into the finality message of epoch e, and let a follower whose newest epoch is e count only messages that carry the
closing digest it recorded. A misled joiner's signatures are then for a history no verifier follows. A certificate that
counts has an honest signer who validated from the true state, and two such certificates share one. The hypothesis then needs **safe verifiers
only**. In the model "verifiers only" fails without the binding and holds with it, for three and four epochs. The duty on
retired rosters no longer extends to members not yet chosen. A misled joiner then costs liveness and not safety.

## Proposition 19 and the three fixes

**Answering for old deadlines.** (a) is correct, and it holds for any arbiter that stops, not only R_1. (b) needs "a correct relay and I_j live":
Theorem 7 assumes both, and the case in question is a lane its parties have forgotten.
State: R_1 keeps one root per deadline with a commit. Later arbiters keep one entry per lane for ever, and since `Endorse(F, fail, Ψ)`
does not ask that anyone but the lane's own R_1 took part, an attacker with an instance of its own can fill them at will. An authenticated dictionary whose
root the arbiter keeps, with paths supplied by the requester, makes both constant. Proposition 14 also needs the committed (I, x, v) kept
after the deadline, which the roots of lanes do not contain.

**The consumed-version table.** It closes its gap: `Out` after `In` cannot occur for a past version. One hash per version for ever is
unbounded but can go under a root in the same way. **It opens a gap for versions not yet reached.** A record may name a version v_j above the current one. Section 11
keeps "the lanes refused at the current version" (l. 1416):

> P1 locks and freezes. P2, its object one version early, refuses T and certifies Out(T). P1 exits with fail. Another
> operation moves P2's object to v_2 and the refusal is dropped. The old Lock(F) is submitted, the arbiter commits, P2 applies commit.

A1 fails with every instance safe, and P2's honest members are convicted. Repair: keep a refusal of T until the
object has passed version v_j. The rule in Section 8.1 ("from then on") is right; only the storage is wrong.

**Receipts from before a hand-off.** Closes its gap and opens none. A statement in ch(H_e) is true for ever, and replay is stopped by versions as before. One digest
is enough, since the newest closing digest contains the earlier ones. Whoever holds the receipt must be able to extend its path to H_e, so the digest needs an append-only tree; say so in Section 11.
Under the window rule a verifier with an expired anchor waits for something outside the protocol, and Theorem 7's time does not include that.

**The last lock height.** It closes the gap for locks. It does not make the record stale, because the fail rule on a free object has no such
height; see the next section. Theorems 3, 6, 7 and 9 hold as stated with all three fixes in.

## Fail on a free object (Table 1, second row)

Theorems 3, 6 and 22 survive the rule: a safe participant that failed while free never locked for T and never will, so no Λ exists. The abuse is elsewhere.

1. **No guard checks F.** Only `Lock` asks that F is well formed and signed by the owner. `Fail(F)` asks for a height, and `Apply` for a
   final certificate and a free object. Anyone can write a record that names somebody else's object with a past deadline, get an honest arbiter's fail, and
   raise the version, again and again. Every signed record of the owner on that version dies. This contradicts the reading of
   Theorem 10 that only signers are affected.
2. **With the signature checked, an expired record still acts.** Its fail certificate can be applied after a_j to a free object at v_j. If the owner has signed a new lane on the same
   version, any holder of the old record can cancel it until it locks. That is a free option for a counterparty.
3. **A jointly held object can be destroyed.** The owner lets F expire and signs a transfer on the same version. An attacker has holder I apply the old fail while E orders
   the transfer. The copies part for ever. The caveat at l. 875 covers this only by calling normal reuse of a version an owner's fault.

Repair: (α) every request carries F, and every guard checks that F is well formed with all owners' signatures. (β) On a free object, `Apply(T, fail, Φ)` also needs the height to be below a_j, **or**, for a
jointly held object, a receipt of the other holder for `Locked(T, x, v)` or `Applied(T, fail)`. That keeps row J0 repaired, because the one-sided lock is what the
rule was for. After both last heights have passed with no lock, nothing of T can act, and the version is safe to reuse. The two holders need one
last height each. I checked (β) by argument, not in a model.

## Theorem 22

Correct. The point to check was (b) without a safe arbiter: if both outcomes rest on final certificates, every arbiter has a contradictory
pair. Otherwise p left on `Out` alone, p' cannot have used `Apply` or its own `Out` would be missing from Ω, and the source p'' of its `In` differs from p
and p', so p'' certified both. No step uses the arbiters. (d) allows unsafe arbiters too: two `In` with different outcomes each have a certificate, and either completes Ω.

## The others

- **Corollary 4**: one threshold per instance closes the earlier hole. Table 2's third row (k ≥ 3) agrees.
- **Theorem 7**: D for R_1, D + δ for each later arbiter and for the application give (m+1)D + mδ. A lock after the deadline can only meet a fail, because Λ was not complete before it.
- **Theorem 10**: (i) is Theorem 3 restated; (iii) follows from Lemma 2 with κ_i ≥ q_i.
- **Proposition 14, Theorem 15, Propositions 16 to 18**: checked line by line, no objection beyond the table above. In 18 the two signer sets meet in at least f + 1 members, so at least one is honest.
- **Lemma 2** says "one roster" and (F2) binds within one epoch. If a roster is reappointed unchanged these differ. Write "one roster in one epoch".

## Checks

**The author's model.** `python3 -I run.py`, once: exit 0, "all as predicted: True", output byte-identical to `run.out`, 488 s on a loaded machine.

**My own** (code at the end; none of the author's functions are used):

| Check | Result |
|---|---|
| `views2.py`: agreement of Theorem 12, complete state spaces, reports fixed on entry, views may be skipped. (m, l, views) = (2,2,3), (3,2,3), (3,3,4), (4,3,3), (5,4,3), (5,3,2) | Holds with s = 2(m−l)+1 in all six, also if unsafe arbiters report later views. Fails with s − 1 in the four cases with s > 1. Fails in all six if arbiters may accept in a view they left |
| `fence2.py`: 3 and 4 epochs, two verifiers, one honest member per later roster, any start and anchor | "next roster only": two chains. "every later roster": one chain. "verifiers only": two chains; with H_{e−1} in the signed bytes: one chain |
| `term.py`: Theorem 12, message by message, m = 3, l = 2 | Step 5: no outcome in 30,000 rounds under the schedule above. Step 5': outcome in view 2. 200 random schedules: both rules finish |
| `small.py`: refusals and old fail certificates | Refusals dropped on a version change: A1 fails, all safe. Kept until v_j has passed: none. Copies of a jointly held object part |

`term.py` samples schedules. It proves the failure of step 5 only together with the argument above, and it does not prove 5'.

## What may be stated as a theorem

- **As they stand:** Corollary 4, Theorems 7 and 10, Theorem 13, Propositions 14, 16, 17, 18, 20, Theorem 15, Theorem 22.
- **After the small repair named above:** Theorem 11 (the fair rule), Proposition 19(b) (relay), Proposition 21 (protected per epoch).
- **After a change of protocol or model:** Theorem 12. Agreement at every point can be stated now. "Every point is attained" needs the consumption bound and
  step 5', and should be credited as known for consensus and ledgers.
- **Not yet:** that a signed record goes stale at a_j, and that joint holding keeps the copies together, until Table 1 is repaired. That the lock table of Section 11 supports the exit, until refusals are kept.

## Code

### `views2.py`

```python
"""Agreement of the Theorem 12 protocol, statement by statement.
A safe arbiter: (view, prepared[v], accepted[v], report[v]); report[v] is what its New(v) carried, fixed on entry
(0 = never entered, -1 = empty, else 1 + view, outcome). It may skip views. Unsafe arbiters put any existing prepared
certificate, or none, in a New. future=True lets them put one of a view >= v (the paper does not forbid it)."""
import sys
from collections import deque
from itertools import combinations

def run(m, l, safe, V, future=False, stale=False):
    bad = m - safe; E = (None,) * V
    s0 = ((0, E, E, E),) * safe
    seen = {s0}; todo = deque([s0])
    while todo:
        s = todo.popleft()
        cert = {(v, o) for v in range(V) for o in "cf" if sum(a[1][v] == o for a in s) + bad >= l}
        fin = {o for v in range(V) for o in "cf" if sum(a[2][v] == o for a in s) + bad >= l}
        if len(fin) > 1: return False, len(seen)
        def valid(v):
            if v == 0: return {"c", "f"}
            R = [a[3][v] for a in s if a[3][v] is not None]; ok = set()
            pool = [c for c in cert if future or c[0] < v]
            for r in range(max(0, l - bad), min(l, len(R)) + 1):
                for S in combinations(R, r):
                    base = [x for x in S if x != ()]
                    for extra in [[]] + ([[c] for c in pool] if r < l else []):
                        P = base + extra
                        if not P: return {"c", "f"}
                        top = max(p[0] for p in P); ok |= {o for u, o in P if u == top}
            return ok
        val = {}
        for i, (v, p, a, n) in enumerate(s):
            nx = []
            if p[v] is None:
                if v not in val: val[v] = valid(v)
                nx += [(v, p[:v] + (o,) + p[v+1:], a, n) for o in val[v]]
            for w in ([v] if not stale else range(v + 1)):     # stale: accepts of old views allowed (a broken rule)
                if a[w] is None: nx += [(v, p, a[:w] + (o,) + a[w+1:], n) for o in "cf" if (w, o) in cert]
            for w in range(v + 1, V):
                h = [u for u in range(w) if a[u] is not None]
                rep = (h[-1], a[h[-1]]) if h else ()
                nx.append((w, p, a, n[:w] + (rep,) + n[w+1:]))
            for t in nx:
                q = tuple(sorted(s[:i] + (t,) + s[i+1:], key=repr))
                if q not in seen: seen.add(q); todo.append(q)
    return True, len(seen)

for m, l, V in ((2,2,3),(3,2,3),(3,3,4),(4,3,3),(5,4,3),(5,3,2)):
    s = 2*(m-l)+1
    for safe, kw in ((s, {}), (s, dict(future=True)), (s-1, {}), (s, dict(stale=True))):
        if safe < 1: continue
        ok, n = run(m, l, safe, V, **kw)
        print(f"m={m} l={l} V={V} safe={safe} {kw or ''}: agreement {'holds' if ok else 'FAILS'}, {n} states", flush=True)
```

### `fence2.py`

```python
"""The fence, E epochs. Followers: verifiers V, W and one honest member J_e of each later roster e; each starts when the
scheduler likes from a true anchor at any epoch it likes. A follower's position: (newest epoch, history true?).
A roster that is not corrupted certifies on the history its honest member recorded.
rules: which followers protect roster e while e is their newest epoch.  bind: the signed bytes carry the closing digest
H_(e-1), and a follower of e counts only receipts whose H_(e-1) is the one it recorded."""
from collections import deque

def run(E, rule, bind=False):
    F = ["V", "W"] + [f"J{e}" for e in range(2, E + 1)]
    def guards(w, e):
        if w in "VW": return True
        j = int(w[1:])
        return {"verifiers": False, "next": j == e + 1, "later": j > e}[rule]
    s0 = (1, frozenset(), (None,) * len(F)); par = {s0: None}; todo = deque([s0])
    while todo:
        s = todo.popleft(); now, cor, pos = s; out = []
        P = dict(zip(F, pos))
        def signs(e, h, frame):
            """a certificate of the true roster e on history h whose H_(e-1) is that of history `frame`"""
            if e in cor: return True
            if e == 1: return h and frame
            x = P[f"J{e}"]
            return x is not None and x[0] == e and x[1] == h and (x[1] == frame)
        def seen_by(e, h):          # acceptable to a follower at (e, true history)
            return signs(e, h, True) or (not bind and signs(e, h, h))
        # Violation: a safe verifier on the true history accepts a false statement, or follows a false hand-off.
        for w in "VW":
            x = P[w]
            if x and (not x[1] or seen_by(x[0], False)):
                tr = []; q = s
                while par[q]: q, lab = par[q]; tr.append(lab)
                return tr[::-1], len(par)
        def put(w, x): return tuple(x if f == w else P[f] for f in F)
        if now < E: out.append((f"roster {now} hands off", (now + 1, cor, pos)))
        for e in range(1, now):
            if e not in cor and not any(x and x[0] == e and guards(w, e) for w, x in P.items()):
                out.append((f"roster {e} corrupted", (now, cor | {e}, pos)))
        for w, x in P.items():
            own = E if w in "VW" else int(w[1:])
            if x is None:
                for e in range(1, min(now, own) + 1):
                    if not (e in cor and guards(w, e)): out.append((f"{w} starts at {e}", (now, cor, put(w, (e, True)))))
                continue
            e, h = x
            if e >= own or (e + 1 in cor and guards(w, e + 1)): continue
            if h and now > e: out.append((f"{w} records the true hand-off of {e}", (now, cor, put(w, (e+1, True)))))
            if not h or seen_by(e, False): out.append((f"{w} records a false hand-off of {e}", (now, cor, put(w, (e+1, False)))))
        for lab, t in out:
            if t not in par: par[t] = (s, lab); todo.append(t)
    return None, len(par)

for E in (3, 4):
    for rule in ("verifiers", "next", "later"):
        for bind in (False, True):
            tr, n = run(E, rule, bind)
            print(f"E={E} rule={rule} bind={bind}: {'one chain' if tr is None else 'TWO CHAINS'}, {n} states", flush=True)
            if tr and E == 3: print("    " + "; ".join(tr))
```

### `term.py`

```python
"""Termination of the Theorem 12 protocol, message by message: m=3, l=2, every arbiter safe, A and B live. C is neither
live nor dead: it goes on ticking and certifying and its statements reach A and B only when the scheduler wants them to.
After round G every statement of A or B is consumed in the next round, and nobody ticks more than once a round, so at most
one tick of any clock falls between a live arbiter's statement and its consumption.
rule "any": enter a view on one statement of it (the paper, step 5). rule "quorum": enter w when m-l+1 arbiters have
certified a statement of a view >= w; run the timer of v only once l arbiters have (forwarding those statements)."""
import random, sys
M, L, UNIT = 3, 2, 10
coord = lambda v: "ABC"[(v - 1) % 3]
class Arb:
    def __init__(s, me, rule):
        s.me, s.rule, s.v, s.t, s.on = me, rule, 1, 0, True
        s.top = {}; s.new = {}; s.prop = {}; s.prep = {}; s.acc = None; s.said = set(); s.out = []; s.done = False
    def say(s, *x):
        if x not in s.said: s.said.add(x); s.out.append((s.me, x))
    def enter(s, v):
        s.v, s.t, s.on = v, 0, s.rule == "any"; s.say("new", v, s.acc)
    def tick(s):
        if s.v == 1 and coord(1) == s.me: s.say("prop", 1, "fail", None)
        if s.on:
            s.t += 1
            if s.t >= s.v * UNIT: s.enter(s.v + 1)
        s.act()
    def get(s, frm, x):
        if x[0] == "fwd":
            for f, y in x[2]: s.get(f, y)
            return
        v = x[1]; s.top[frm] = max(s.top.get(frm, 1), v)
        if x[0] == "new": s.new.setdefault(v, {})[frm] = (frm, x)
        if x[0] == "prop" and frm == coord(v): s.prop.setdefault(v, x[2])
        if x[0] == "prep": s.prep.setdefault((v, x[2]), set()).add(frm)
        s.act()
    def act(s):
        tops = sorted(s.top.values(), reverse=True)
        w = tops[0] if s.rule == "any" and tops else tops[M - L] if len(tops) > M - L else 1
        if w > s.v: s.enter(w)
        v = s.v
        if not s.on and sum(t >= v for t in s.top.values()) >= L:
            s.on = True
            s.say("fwd", v, tuple(sorted((e for u, d in s.new.items() if u >= v for e in d.values()), key=repr)))
        N = s.new.get(v, {})
        if coord(v) == s.me and v > 1 and len(N) >= L and not any(q[0] == "prop" and q[1] == v for q in s.said):
            P = [e[1][2] for e in N.values() if e[1][2]]
            s.say("prop", v, max(P)[1] if P else "fail", None)
        if v in s.prop: s.say("prep", v, s.prop[v]) if not any(q[:2] == ("prep", v) for q in s.said) else None
        for (u, o), who in list(s.prep.items()):
            if u == v and len(who) >= L and ("acc", v, o) not in s.said: s.acc = (v, o); s.say("acc", v, o)

def run(rule, rounds, sched, seed=0, G=40):
    rng = random.Random(seed); X = {n: Arb(n, rule) for n in "ABC"}; held = []; box = []; accs = {}
    changes = 0
    for r in range(rounds):
        for n in "AB":
            for m in box:
                X[n].get(*m)
        a, c = X["A"], X["C"]
        v = max(X["A"].v, X["B"].v)
        give = []
        if r > G:
            if sched == "aimed":            # hold C back until the live arbiters stand together in a view of A or B
                if coord(v) != "C" and c.v > v and X["A"].v == X["B"].v and c.v > 1:
                    give = [m for m in held if m[1][1] == v + 1]
            elif rng.random() < .3 and held: give = rng.sample(held, rng.randint(1, len(held)))
        for m in give:
            held.remove(m)
            for n in "AB": X[n].get(*m)
        if r > G or r % 3 == 0: c.tick()
        # C hears itself and, for its own timer, whatever A and B said.
        for m in box: c.get(*m)
        live_tick = r <= G or (coord(v) != "C" or c.v >= v + 3 or rule == "quorum") if sched == "aimed" else True
        if live_tick:
            for n in "AB":
                if sched == "aimed" or rng.random() < .8: X[n].tick()
        new = []
        for n in "ABC":
            o, X[n].out = X[n].out, []
            for m in o:
                X[n].get(*m) if n != "C" else c.get(*m)
                if m[1][0] == "acc": accs.setdefault(m[1][1:], set()).add(n) if n != "C" else None
                (held if n == "C" else new).append(m)
        early = box if r < G else []
        box = new if r >= G else []
        if r < G: held_live = globals().setdefault("_h", []); held_live += new
        if r == G: box = globals().pop("_h", []) + new
        if any(len(w) >= L for w in accs.values()): return f"final in view {[k[0] for k, w in accs.items() if len(w) >= L][0]}, round {r}"
    return f"no outcome in {rounds} rounds; A in view {X['A'].v}, B in {X['B'].v}, C in {X['C'].v}"
if __name__ == "__main__":
    for rule in ("any", "quorum"):
        for n in (3000, 30000): print(rule, "aimed:", run(rule, n, "aimed"), flush=True); globals().pop("_h", None)
        res = []
        for seed in range(200): res.append(run(rule, 6000, "random", seed)); globals().pop("_h", None)
        print(rule, "random schedules without an outcome:", sum(x.startswith("no") for x in res), "of 200")
```

### `small.py`

```python
"""Three traces on the rules of Table 1 and Section 8.1, enumerated. All instances safe.
1. refusals: P1, P2 and one arbiter with the exit; T names version 1 of P2's object, which is at version 0. P2 keeps its refusals
   'for the current version' (Section 11) or until version v has passed.
2. stale: an ordinary or a jointly held object at version 0, a fail certificate for an old record F that names it, and one
   later operation signed by the owner on version 0."""
def reach(s0, succ):
    par = {s0: None}; todo = [s0]
    for s in todo:
        for lab, t in succ(s):
            if t not in par: par[t] = (s, lab); todo.append(t)
    return par
def path(par, s):
    out = []
    while par[s]: s, lab = par[s]; out.append(lab)
    return out[::-1]
def refusals(keep):
    # p1: 0 free 1 locked 2 frozen, or outcome; p2: (version, state, refused); certs; past deadline
    def succ(s):
        p1, (ver, st, ref), C, late = s; o = []
        g = lambda lab, p1=p1, p2=(ver, st, ref), c=(), late=late: o.append((lab, (p1, p2, C | set(c), late)))
        com = {"dec c", "lock1", "lock2"} <= C; fail = "dec f" in C
        if p1 == 0: g("P1 locks", 1, c=["lock1"])
        if p1 == 1: g("P1 freezes", 2, c=["out1"])
        if p1 == 1 and com: g("P1 applies commit", "c", c=["in1c"])
        if p1 == 1 and fail: g("P1 applies fail", "f", c=["in1f"])
        if p1 == 2 and "out2" in C: g("P1 exits with fail", "f")
        if p1 == 2 and "in2c" in C and com: g("P1 exits with commit", "c")
        if p1 == 2 and "in2f" in C: g("P1 exits with fail", "f")
        if ver == 0: g("another operation moves P2's object to version 1", p2=(1, st, ref and keep))
        if ver == 1 and st == 0 and not ref: g("P2 locks", p2=(1, 1, ref), c=["lock2"])
        if st == 0 and not ref and "out1" in C: g("P2 refuses T", p2=(ver, st, True), c=["out2"])
        if st == 1 and "out1" in C: g("P2 freezes", p2=(ver, 2, ref), c=["out2"])
        if st == 1 and com: g("P2 applies commit", p2=(2, "c", ref), c=["in2c"])
        if st == 1 and fail: g("P2 applies fail", p2=(2, "f", ref), c=["in2f"])
        if st == 2 and "in1c" in C and com: g("P2 exits with commit", p2=(2, "c", ref))
        if st == 2 and ("in1f" in C or "out1" in C): g("P2 exits with fail", p2=(2, "f", ref))
        if not late: g("deadline", late=True)
        if not late and {"lock1", "lock2"} <= C and not {"dec c", "dec f"} & C: g("R commits", c=["dec c"])
        if late and not {"dec c", "dec f"} & C: g("R fails", c=["dec f"])
        return [(l, (a, b, frozenset(c), d)) for l, (a, b, c, d) in o]
    par = reach((0, (0, 0, False), frozenset(), False), succ)
    bad = [s for s in par if {s[0], s[1][1]} == {"c", "f"}]
    return len(par), path(par, bad[0]) if bad else None
def stale(holders):
    def succ(s):
        for h in range(holders):
            if s[h] == "v0":
                yield f"holder {h+1} applies the old fail: version 1, same owner", s[:h] + ("v1 old owner",) + s[h+1:]
                yield f"holder {h+1} orders the owner's operation: version 1, new owner", s[:h] + ("v1 new owner",) + s[h+1:]
    par = reach(("v0",) * holders, succ)
    ends = [s for s in par if not list(succ(s))]
    return [path(par, s) for s in ends if len(set(s)) > 1 or holders == 1 and s[0] == "v1 old owner"]
for keep in (False, True): print("refusals kept past a version change:", keep, refusals(keep))
print("one holder, operation lost:", stale(1)); print("two holders, copies part:", stale(2)[0])
```
