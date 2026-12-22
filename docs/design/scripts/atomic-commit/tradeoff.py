"""The liveness trade-off for commit with m arbiters.

Part 1 runs the proof of the lower bound as an algorithm. Given a protocol with
a committing run it builds every world W^a_j and every split execution of the
proof, simulates them, and returns the violations of validity, independent
termination and agreement that it meets. The protocols are random tables and a
few fixed ones; one that satisfied all properties below the bound would return
none.

Part 2 checks agreement for the protocol that meets the bound: arbiters that
vote in views with quorums of l. Every safe arbiter may accept every justified
outcome, so coordinators are not modelled and all their behaviours are covered.
Unsafe arbiters certify everything that verifies.
"""
import random
from collections import Counter, deque
from itertools import combinations, product


class Protocol:
    """kind: "random", "chain", or an integer q (independent arbiters, q of
    them decide)."""

    def __init__(self, m, kind, seed=0):
        self.m, self.kind = m, kind
        self.rng, self.table = random.Random(seed), {}

    def draw(self, key, weights):
        if key not in self.table:
            self.table[key] = self.rng.choices(range(len(weights)), weights)[0]
        return self.table[key]

    def react(self, i, seen, outs):
        """Next output of instance i, or None."""
        def voted(o):
            return frozenset(x[0] for x in seen
                             if isinstance(x, tuple) and x[1] == ("vote", o))
        c, f = voted("commit"), voted("fail")
        if i[0] == "P":
            if "request" not in seen:
                return None
            if ("lock",) not in outs:
                return ("lock",)
            if any(o[0] == "apply" for o in outs):
                return None
            if self.kind == "random":
                x = self.draw((i, c, f), [
                    2, 1 + 3 * len(c) * (not f) + len(c),
                    1 + 3 * len(f) * (not c) + len(f)]) if c | f else 0
                return ("apply", ("commit", "fail")[x - 1]) if x else None
            q = self.m if self.kind == "chain" else self.kind
            return ("apply", "commit") if len(c) >= q else \
                ("apply", "fail") if len(f) >= q else None
        if any(o[0] == "vote" for o in outs):
            return None
        locks = all((p, ("lock",)) in seen for p in ("P1", "P2"))
        late = "tick" in seen
        if self.kind == "random":
            x = self.draw((i, locks, late, c, f), [
                1 if late else 3, 6 * locks + 2 * len(c) * locks,
                5 * late + 2 * len(f)])
            return ("vote", ("commit", "fail")[x - 1]) if x else None
        n = int(i[1:])
        if self.kind == "chain" and n > 1:
            before = {f"A{j}" for j in range(1, n)}
            return ("vote", "commit") if locks and before <= c else \
                ("vote", "fail") if before <= f else None
        return ("vote", "commit") if locks else \
            ("vote", "fail") if late else None


class World:
    def __init__(self, p, names):
        self.p = p
        self.seen = {n: frozenset() for n in names}
        self.outs = {n: () for n in names}

    def copy(self):
        w = World(self.p, ())
        w.seen, w.outs = dict(self.seen), dict(self.outs)
        return w

    def take(self, n, x):
        self.seen[n] |= {x}
        while (o := self.p.react(n, self.seen[n], self.outs[n])) is not None \
                and o not in self.outs[n]:
            self.outs[n] += (o,)

    def outcome(self, n):
        return next((o[1] for o in self.outs[n] if o[0] == "apply"), None)

    def inputs(self, n, sources):
        """(own input?, input) not yet consumed"""
        out = [(False, (a, o)) for a in sources for o in self.outs[a]
               if o[0] != "apply" and a != n]
        out.append((True, "request" if n[0] == "P" else "tick"))
        return [x for x in out if x[1] not in self.seen[n]]

    def alone(self, side):
        """The fixed fair rule: statements first, then requests and ticks."""
        while True:
            todo = [(own, n, x) for n in side for own, x in self.inputs(n, side)]
            if not todo:
                return self
            own, n, x = min(todo, key=lambda t: t[0])
            self.take(n, x)


def violations(p, m, l, rng):
    A = [f"A{i}" for i in range(1, m + 1)]
    names = ["P1", "P2"] + A
    for _ in range(40):
        w, E = World(p, names), []
        while not (w.outcome("P1") and w.outcome("P2")):
            todo = [(n, x) for n in names for _, x in w.inputs(n, names)]
            if not todo:
                break
            early = [t for t in todo if t[1] != "tick"]
            n, x = rng.choice(early if early and rng.random() < .95 else todo)
            E.append((n, x))
            w.take(n, x)
        if w.outcome("P1") == "commit" == w.outcome("P2"):
            break
    else:
        return None                     # no committing run found
    L1, L2 = (A[:l], A[m - l:]) if 2 * l > m else (A[:m - l], A[m - l:])
    Q = set(L1) & set(L2)
    sides = {"P1": ["P1"] + L1, "P2": ["P2"] + L2}
    pre = [World(p, names)]
    for n, x in E:
        w = pre[-1].copy()
        w.take(n, x)
        pre.append(w)
    found = set()
    for w0 in pre:
        for me, other in (("P1", "P2"), ("P2", "P1")):
            w = w0.copy().alone(sides[me])
            if w.outcome(me) == "commit" and ("lock",) not in w.outs[other]:
                found.add("V")
            if ("lock",) in w.outs[me] and not w.outcome(me):
                found.add("IT")

    def split(a, b):
        x = pre[a].copy().alone(sides["P1"]).outcome("P1")
        y = pre[b].copy().alone(sides["P2"]).outcome("P2")
        return x and y and x != y
    for j in range(len(pre)):
        if split(j, j) or j < len(E) and E[j][0] in Q and (
                split(j, j + 1) or split(j + 1, j)):
            found.add("AG")
    return found


def views(m, l, bad, V):
    """Can two outcomes become final? Each safe arbiter has a view, one vote
    per view ("prepare") and one acceptance per view ("accept")."""
    n = m - bad
    empty = (None,) * V
    s0 = ((0, empty, empty),) * n
    seen, todo = {s0}, deque([s0])

    def prepared(s, v, o):
        return sum(a[1][v] == o for a in s) + bad >= l

    def highest(a, v):
        """What a safe arbiter reports when it enters view v."""
        return max((u for u in range(v) if a[2][u] is not None), default=-1)

    def justified(s, v, o):
        if v == 0:
            return True
        inside = [(highest(a, v), a) for a in s if a[0] >= v]
        for r in range(max(0, l - bad), len(inside) + 1):
            for J in combinations(inside, r):
                top = max((h for h, _ in J), default=-1)
                known = {a[2][top] for h, a in J if h == top >= 0}
                if top < 0 or o in known:
                    return True
                # An unsafe arbiter reports any prepared outcome.
                if r < l and any(prepared(s, u, o)
                                 for u in range(top, v)):
                    return True
        return False

    while todo:
        s = todo.popleft()
        final = {o for v in range(V) for o in "cf"
                 if sum(a[2][v] == o for a in s) + bad >= l}
        if len(final) > 1:
            return True, len(seen)
        for i, (v, prep, acc) in enumerate(s):
            nexts = []
            for o in "cf":
                if prep[v] is None and justified(s, v, o):
                    nexts.append((v, prep[:v] + (o,) + prep[v + 1:], acc))
                if acc[v] is None and prepared(s, v, o):
                    nexts.append((v, prep, acc[:v] + (o,) + acc[v + 1:]))
            if v + 1 < V:
                nexts.append((v + 1, prep, acc))
            for a in nexts:
                t = tuple(sorted(s[:i] + (a,) + s[i + 1:], key=repr))
                if t not in seen:
                    seen.add(t)
                    todo.append(t)
    return False, len(seen)


def report(samples=1500):
    good, rng = True, random.Random(7)
    print("   The proof run on random protocols; chain and quorum rules "
          "beside them")
    for m, l in ((2, 1), (3, 1), (3, 2), (4, 2), (4, 3), (5, 3), (5, 4),
                 (2, 2), (3, 3)):
        kinds, runs, escaped = Counter(), 0, 0
        for seed in range(samples):
            v = violations(Protocol(m, "random", seed), m, l, rng)
            if v is None:
                continue
            runs += 1
            escaped += not v
            kinds.update(v)
        fixed = {k: "+".join(sorted(violations(Protocol(m, k), m, l, rng)))
                 for k in ["chain", *range(1, m + 1)]}
        good &= not escaped and all(fixed.values())
        s = 2 * (m - l) if 2 * l > m else m
        print(f"   m={m} l={l}, {s} arbiters safe in a split: {runs} "
              f"protocols with a committing run, {escaped} without a "
              f"violation; {dict(sorted(kinds.items()))}; {fixed}")
    print("   Agreement of the view protocol with quorums of l")
    for m, l, V in ((2, 2, 3), (3, 2, 3), (3, 3, 3), (4, 3, 3), (5, 4, 3)):
        s = 2 * (m - l) + 1
        for safe in (s, s - 1):
            broken, n = views(m, l, m - safe, V)
            good &= broken == (safe < s)
            print(f"   m={m} l={l}, {safe} arbiters safe, {V} views: "
                  f"{n} states{' until a split' if broken else ''}; "
                  f"agreement {'fails' if broken else 'holds'}")
    return good


if __name__ == "__main__":
    print(report())
