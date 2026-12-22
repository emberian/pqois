"""Termination of the view protocol that meets the trade-off bound.

There are m arbiters. The first l are safe and live, l > m/2. The others do
anything. No clock ticks more than beta times between the certification of a
statement by a live arbiter and its consumption by a live one. The timer of
view v runs for v * tau ticks.

Part 1, `one_view`: one view with a live coordinator, every schedule. The proof
says that all live arbiters accept before the first of them has counted
4 * beta ticks and one more.

Part 2, `Run`: the whole protocol, message by message, under hostile random
schedules. The others are "slow" (safe, neither live nor dead) or "unsafe"
(they claim views, equivocate, and report any certificate that verifies). Every
view v with a live coordinator that starts after stabilization and has
v * tau > 4 * beta must end with every live arbiter accepting one outcome.

`ties`: two prepared certificates of one view can be for different outcomes if
2l - m arbiters are unsafe. "any": a proposal of either is valid. "none": no
proposal from such a set is valid.
"""
import random

BETA, TAU = 2, 1
NOT, DONE = -1, 99          # a message: not certified, 0..beta waiting, consumed


def one_view(m, l, coord, target, beta):
    """Arbiter 0 is the first live one to leave the view; its timer starts at
    tick 0. Only its clock matters: the others may be as slow as they like. A
    waiting message carries the ticks of that clock since it was certified. The
    m - l others add any statement at any moment. Returns the largest tick
    count at which `target` has not accepted, and the number of states."""
    others, live = m - l, range(l)

    def put(t, i, x):
        return t[:i] + (x,) + t[i + 1:]

    def sent(i, to):
        return DONE if i == to else 0

    # State: ticks; who is in the view; New from each to the coordinator;
    # Started from 0 to each; Propose to each; Prepare from each to the target;
    # whether the target has accepted.
    todo = []
    for mask in range(1 << (l - 1)):
        inside = (True,) + tuple(bool(mask >> i & 1) for i in range(l - 1))
        if sum(inside) + others >= l:
            todo.append((0, inside, tuple(sent(i, coord) if inside[i] else NOT
                                          for i in live),
                         tuple(sent(i, 0) for i in live),
                         (NOT,) * l, (NOT,) * l, False))
    seen, latest = set(todo), -1
    while todo:
        ticks, inside, new, start, prop, prep, accepted = todo.pop()
        if accepted:
            continue
        latest, out = max(latest, ticks), []

        def enter(i, inside, new):
            return (inside, new) if inside[i] else (
                put(inside, i, True), put(new, i, sent(i, coord)))

        def then(inside, new, start, prop, prep):
            """What a live arbiter does at once."""
            if inside[coord] and prop[coord] == NOT and new.count(DONE) >= l:
                prop = tuple(sent(i, coord) for i in live)
            prep = tuple(sent(i, target) if prep[i] == NOT and inside[i]
                         and prop[i] == DONE else prep[i] for i in live)
            out.append((ticks, inside, new, start, prop, prep,
                        inside[target] and prep.count(DONE) >= l))

        for i in live:
            if 0 <= new[i] <= beta:
                a, b = enter(coord, inside, put(new, i, DONE))
                then(a, b, start, prop, prep)
            if 0 <= start[i] <= beta:
                a, b = enter(i, inside, new)
                then(a, b, put(start, i, DONE), prop, prep)
            if 0 <= prop[i] <= beta:
                a, b = enter(i, inside, new)
                then(a, b, start, put(prop, i, DONE), prep)
            if 0 <= prep[i] <= beta:
                then(inside, new, start, prop, put(prep, i, DONE))
            if not inside[i] and others:
                a, b = enter(i, inside, new)
                then(a, b, start, prop, prep)
        if inside[coord] and prop[coord] == NOT \
                and new.count(DONE) + others >= l:
            then(inside, new, start,
                 tuple(sent(i, coord) for i in live), prep)
        if inside[target] and prep.count(DONE) + others >= l:
            out.append((ticks, inside, new, start, prop, prep, True))
        if all(beta not in t for t in (new, start, prop, prep)):
            older = [tuple(x + 1 if 0 <= x < beta else x for x in t)
                     for t in (new, start, prop, prep)]
            out.append((ticks + 1, inside, *older, accepted))
        for t in out:
            if t not in seen:
                seen.add(t)
                todo.append(t)
    return latest, len(seen)


class Arbiter:
    def __init__(self, me):
        self.me, self.view, self.ticks, self.running = me, 1, 0, True
        self.last = None                    # (view, outcome) accepted last
        self.heard, self.new, self.valid, self.votes = {}, {}, {}, {}
        self.said, self.accepted = set(), {}

    def has(self, kind, view):
        return any(x[:2] == (kind, view) for x in self.said)


class Run:
    def __init__(self, m, l, others, scheduler, seed, ties="any", stable=0):
        self.rng = random.Random(seed)
        self.m, self.l, self.others = m, l, others
        self.scheduler, self.ties, self.stable = scheduler, ties, stable
        self.turn = list(range(m))
        self.rng.shuffle(self.turn)
        self.arb = [Arbiter(i) for i in range(m)]
        self.waiting, self.held = [], []    # among the live; from the others
        self.started, self.prepares, self.now = {}, {}, 0
        self.running = range(m if others == "slow" else l)
        for i in self.running:
            self.act(self.arb[i])

    def coordinator(self, v):
        return self.turn[(v - 1) % self.m]

    def say(self, x, st):
        x.said.add(st)
        if st[0] == "prepare":
            self.prepares.setdefault(st[1:], set()).add(x.me)
        self.take(x, x.me, st)
        for j in self.running:
            if j == x.me:
                continue
            if x.me < self.l and j < self.l:
                self.waiting.append([j, x.me, st, [0] * self.l])
            elif j < self.l:
                self.held.append((j, x.me, st))
            else:
                self.take(self.arb[j], x.me, st)

    def take(self, x, sender, st):
        kind, v = st[:2]

        def hear(a, u):
            x.heard[a] = max(u, x.heard.get(a, 1))
        hear(sender, v)
        if kind == "started":
            for a, u in st[2]:
                hear(a, u)
        elif kind == "new":
            x.new.setdefault(v, {}).setdefault(sender, st[2])
        elif kind == "propose" and sender == self.coordinator(v):
            for a, _ in st[3]:
                hear(a, v)
            if self.justified(v, st[2], st[3]):
                x.valid.setdefault(v, st[2])
        elif kind == "prepare":
            x.votes.setdefault(st[1:], set()).add(sender)

    def justified(self, v, outcome, reports):
        if v == 1:
            return True
        if len({a for a, _ in reports}) < self.l:
            return False
        shown = [p for _, p in reports if p]
        if not shown:
            return True
        top = {o for u, o in shown if u == max(shown)[0]}
        return outcome in top and (self.ties == "any" or len(top) == 1)

    def enter(self, x, v):
        x.view, x.ticks, x.running = v, 0, False
        self.say(x, ("new", v, x.last))

    def act(self, x):
        while True:
            heard = sorted(x.heard.values(), reverse=True)
            need = self.m - self.l + 1
            if len(heard) >= need and heard[need - 1] > x.view:
                self.enter(x, heard[need - 1])
                continue
            v = x.view
            here = tuple(sorted((a, u) for a, u in x.heard.items() if u >= v))
            if not x.running and len(here) >= self.l:
                x.running = True
                if x.me < self.l:
                    self.started.setdefault(v, self.now)
                self.say(x, ("started", v, here))
                continue
            if self.coordinator(v) == x.me and not x.has("propose", v):
                if v == 1 and x.ticks >= TAU:
                    self.say(x, ("propose", 1, self.rng.choice("cf"), ()))
                    continue
                if v > 1 and len(x.new.get(v, ())) >= self.l:
                    reports = tuple(sorted(x.new[v].items()))
                    shown = [p for _, p in reports if p]
                    o = max(shown)[1] if shown else self.rng.choice("cf")
                    self.say(x, ("propose", v, o, reports))
                    continue
            if v in x.valid and not x.has("prepare", v):
                self.say(x, ("prepare", v, x.valid[v]))
                continue
            ready = [o for (u, o), who in x.votes.items()
                     if u == v and len(who) >= self.l]
            if ready and v not in x.accepted:
                x.accepted[v], x.last = ready[0], (v, ready[0])
                self.say(x, ("accept", v, ready[0]))
                continue
            return

    def lie(self):
        """One forged statement of an unsafe arbiter, shown to one live one."""
        rng, l, m = self.rng, self.l, self.m
        x, me = self.arb[rng.randrange(l)], rng.randrange(l, m)
        v = max(1, x.view + rng.choice((0, 0, 0, 1, 1, 5)))
        known = [k for k, who in self.prepares.items()
                 if len(who) + m - l >= l and k[0] < v]
        kind = rng.choice(("new", "prepare", "accept", "propose"))
        if kind == "new":
            st = (kind, v, rng.choice(known)
                  if known and rng.random() < .7 else None)
        elif kind != "propose":
            st = (kind, v, rng.choice("cf"))
        else:
            me = self.coordinator(v)
            if me < l:
                return
            real = [(i, s[2]) for i in range(l) for s in self.arb[i].said
                    if s[:2] == ("new", v)]
            st = (kind, v, "cf"[x.me % 2], tuple(real[:l]) + tuple(
                (a, rng.choice(known) if known else None)
                for a in range(l, m)))
        self.take(x, me, st)
        self.act(x)
        if kind == "propose" and rng.random() < .8:
            self.take(x, me, ("prepare", v, st[2]))
            self.act(x)

    def tick(self, x):
        x.ticks += x.running
        if x.running and x.ticks >= x.view * TAU:
            self.enter(x, x.view + 1)
        self.act(x)

    def step(self):
        rng, live = self.rng, self.arb[:self.l]
        self.now += 1
        stable = self.now >= self.stable
        if self.now == self.stable:
            for w in self.waiting:
                w[3] = [0] * self.l
        if self.others == "unsafe" and rng.random() < .35:
            self.lie()
        if self.held and rng.random() < .3:
            k = rng.randrange(len(self.held)) if self.scheduler != "aimed" \
                else max(range(len(self.held)),
                         key=lambda q: self.held[q][2][1])
            j, sender, st = self.held.pop(k)
            self.take(self.arb[j], sender, st)
            self.act(self.arb[j])
        self.held = self.held[-300:]
        if self.others == "slow":
            for x in self.arb[self.l:]:
                if x.view < max(a.view for a in live) + 4 \
                        and rng.random() < .5:
                    self.tick(x)
        may = [x for x in live if not stable
               or all(w[3][x.me] < BETA for w in self.waiting)]
        timed = [x for x in may if x.running]
        if self.scheduler == "random":
            now = rng.random() < .5
        else:                               # time runs as fast as it can
            now = bool(timed) or not self.waiting
        if now and may:
            x = max(timed, key=lambda a: a.ticks - a.view * TAU) \
                if timed and self.scheduler != "random" else rng.choice(may)
            if stable:
                for w in self.waiting:
                    w[3][x.me] += 1
            self.tick(x)
        elif self.waiting and stable:
            due = [k for k, w in enumerate(self.waiting)
                   if max(w[3]) >= BETA] or range(len(self.waiting))
            j, sender, st, _ = self.waiting.pop(rng.choice(list(due)))
            self.take(self.arb[j], sender, st)
            self.act(self.arb[j])

    def play(self, upto=40, steps=40000):
        """(late views in which all live arbiters accepted one outcome, late
        views in which not, whether an outcome was reached)"""
        live = self.arb[:self.l]
        while self.now < steps and min(x.view for x in live) <= upto:
            self.step()
        done = min(x.view for x in live)
        ends = [len({x.accepted.get(v) for x in live}) == 1
                and v in live[0].accepted
                for v, t in self.started.items()
                if v > 1 and t > self.stable and v < done
                and self.coordinator(v) < self.l and v * TAU > 4 * BETA]
        agreed = any(v in x.accepted and all(
            y.accepted.get(v) == x.accepted[v] for y in live)
            for x in live for v in x.accepted)
        return sum(ends), len(ends) - sum(ends), agreed


def tie(rule, seed):
    """m = 3, l = 2. In view 1 the unsafe arbiter coordinated, proposed commit
    to one live arbiter and fail to the other, and prepared both. Then it is
    silent for ever. The first view that both accept, or None by view 60."""
    run = Run(3, 2, "silent", "random", seed, rule)
    for x, o in zip(run.arb, "cf"):
        x.last = (1, o)
        x.accepted[1] = o
        run.enter(x, 2)
        run.act(x)
    while min(x.view for x in run.arb[:2]) <= 60 and run.now < 60000:
        run.step()
    a, b = run.arb[0].accepted, run.arb[1].accepted
    return min((v for v in a if a[v] == b.get(v)), default=None), \
        min(x.view for x in run.arb[:2])


def report(seeds=25):
    good, pairs = True, [(m, l) for m in (3, 4, 5)
                         for l in range(m // 2 + 1, m + 1)]
    print("   One view with a live coordinator, every schedule: the last tick "
          "of the first arbiter to leave at\n   which some live one has not "
          "accepted")
    for m, l in pairs:
        for beta in (1, 2) if l < 4 else (1,):
            res = [one_view(m, l, c, t, beta) for c in (0, 1)
                   for t in sorted({0, 1, min(2, l - 1)})]
            latest = max(x for x, _ in res)
            good &= latest == (4 if l < m else 3) * beta
            print(f"   m={m} l={l} beta={beta}: {latest}; "
                  f"{len(res)} choices of coordinator and arbiter, "
                  f"{sum(n for _, n in res)} states")
    print("   The whole protocol, late views with a live coordinator")
    for m, l in pairs:
        for others in ("slow", "unsafe") if l < m else ("slow",):
            res = [Run(m, l, others, scheduler, seed,
                       stable=150 * (seed % 2)).play()
                   for scheduler in ("random", "aimed", "fast")
                   for seed in range(seeds)]
            yes, no = sum(x[0] for x in res), sum(x[1] for x in res)
            good &= not no and all(x[2] for x in res)
            print(f"   m={m} l={l}{f', {m - l} {others}' * (l < m)}: "
                  f"{len(res)} schedules; accepted by all live in {yes}, not "
                  f"in {no}; without an outcome {sum(not x[2] for x in res)}")
    print("   Two outcomes prepared in one view, m=3 l=2, one unsafe arbiter "
          "that is silent afterwards")
    for rule in ("none", "any"):
        res = [tie(rule, seed) for seed in range(100)]
        stuck = sum(v is None for v, _ in res)
        good &= stuck == (100 if rule == "none" else 0)
        print(f"   {rule} of the two may be proposed: {stuck} of 100 "
              f"schedules without an outcome by view "
              f"{min(v for _, v in res) - 1}")
    return good


if __name__ == "__main__":
    print(report())
