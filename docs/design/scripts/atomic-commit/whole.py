"""Whole runs of the view protocol, every schedule.

`views.one_view` follows one view, one clock and one arbiter that has yet to
accept. Here nothing is reduced: l live arbiters run from view 1, message by
message, and the other m - l may supply any statement at any moment.
The network stabilizes at any moment at which no live arbiter is past view
`late`. Before it a statement may wait without bound. After it no clock ticks
more than beta times between the certification of a statement by a live arbiter
and its consumption by a live one. The timer of view v runs for v * tau ticks.

The target is the first view v > `late` with a live coordinator and
v * tau > 4 * beta. The claim: every live arbiter accepts in it before any
leaves it, and there is no state in which nothing more happens.

Outcomes are left out. With the clause for two outcomes every proposal of a
live coordinator is valid, and in its view l statements for a second outcome
would need one of a live arbiter.
"""
from itertools import permutations
from typing import NamedTuple


class Arb(NamedTuple):
    view: int
    ticks: int
    running: bool
    heard: tuple                # the highest view stated by each live arbiter
    new: frozenset              # live senders of New for this view
    proposed: bool
    votes: frozenset            # live senders of Prepare for this view
    prepared: bool
    accepted: bool


class Msg(NamedTuple):
    to: int
    sender: int
    kind: str
    view: int
    heard: tuple                # what a Started contains
    age: tuple                  # ticks of each live clock while it waits
    kept: bool                  # consumed, for a view not yet entered


def explore(m, l, beta, tau, turn, late, target=None):
    others, live, need = m - l, range(l), m - l + 1
    zero = (0,) * l

    def coordinator(v):
        return turn[(v - 1) % m]
    if target is None:
        target = late + 1 if late else 2
        while coordinator(target) >= l or target * tau <= 4 * beta:
            target += 1

    def send(msgs, i, kind, v, heard=()):
        return msgs | {Msg(j, i, kind, v, heard, zero, False)
                       for j in live if j != i}

    def enter(a, msgs, i, v):
        heard = a.heard[:i] + (v,) + a.heard[i + 1:]
        return Arb(v, 0, False, heard, frozenset({i}), False, frozenset(),
                   False, False), send(msgs, i, "new", v)

    def settle(stable, arbs, msgs, i):
        """What arbiter i does at once, with live statements only."""
        a = arbs[i]
        while True:
            v = a.view
            kept = [x for x in msgs if x.to == i and x.kept and x.view == v]
            top = sorted(a.heard, reverse=True)
            if kept:
                x = kept[0]
                msgs = msgs - {x}
                a = consume(a, x)
            elif need <= l and top[need - 1] > v:
                a, msgs = enter(a, msgs, i, top[need - 1])
            elif not a.running and sum(u >= v for u in a.heard) >= l:
                a = a._replace(running=True)
                msgs = send(msgs, i, "started", v, a.heard)
            elif v > 1 and coordinator(v) == i and not a.proposed \
                    and len(a.new) >= l:
                a = a._replace(proposed=True)
                msgs = send(msgs, i, "propose", v)
            elif a.proposed and not a.prepared:
                a = a._replace(prepared=True, votes=a.votes | {i})
                msgs = send(msgs, i, "prepare", v)
            elif not a.accepted and len(a.votes) >= l:
                a = a._replace(accepted=True)
                msgs = send(msgs, i, "accept", v)
            else:
                break
        arbs = arbs[:i] + (a,) + arbs[i + 1:]
        # A statement of a view that its reader has passed changes nothing.
        return stable, arbs, frozenset(
            x for x in msgs if x.view >= arbs[x.to].view)

    def consume(a, x):
        """a statement of the view that a is in"""
        if x.kind == "new":
            return a._replace(new=a.new | {x.sender})
        if x.kind == "propose":
            return a._replace(proposed=True)
        if x.kind == "prepare":
            return a._replace(votes=a.votes | {x.sender})
        return a

    def succ(s):
        stable, arbs, msgs = s
        out, moves = [], False
        if not stable:
            out.append((True, arbs, frozenset(
                x._replace(age=zero) for x in msgs)))
        for x in msgs:
            if x.kept:
                continue
            moves, a = True, arbs[x.to]
            heard = list(a.heard)
            heard[x.sender] = max(heard[x.sender], x.view)
            if x.kind == "started":
                heard = [u if j == x.to else max(u, w) for j, (u, w)
                         in enumerate(zip(heard, x.heard))]
            a, rest = a._replace(heard=tuple(heard)), msgs - {x}
            if x.kind == "started" and x.view > a.view:
                a, rest = enter(a, rest, x.to, x.view)
            if x.view == a.view:
                a = consume(a, x)
            elif x.kind in ("new", "propose", "prepare"):
                rest = rest | {x._replace(age=zero, kept=True)}
            out.append(settle(stable, arbs[:x.to] + (a,) + arbs[x.to + 1:],
                              rest, x.to))
        for i in live:
            a = arbs[i]
            v = a.view

            def step(b, msgs=msgs):
                out.append(settle(stable, arbs[:i] + (b,) + arbs[i + 1:],
                                  msgs, i))
            if not stable or all(x.kept or x.age[i] < beta for x in msgs):
                older = msgs if not stable else frozenset(
                    x if x.kept else x._replace(age=tuple(
                        t + (j == i) for j, t in enumerate(x.age)))
                    for x in msgs)
                if a.running:
                    moves = True
                    if a.ticks + 1 >= v * tau:
                        step(*enter(a, older, i, v + 1))
                    else:
                        step(a._replace(ticks=a.ticks + 1), older)
                else:
                    out.append((stable, arbs, older))
            if v == 1 and coordinator(1) == i and not a.proposed:
                step(a._replace(proposed=True), send(msgs, i, "propose", 1))
            if not others:
                continue
            # With statements of the others at hand.
            for w in range(v + 1, max(a.heard) + 1):
                step(*enter(a, msgs, i, w))
            if not a.running and sum(u >= v for u in a.heard) + others >= l:
                step(a._replace(running=True),
                     send(msgs, i, "started", v, a.heard))
            if v > 1 and coordinator(v) == i and not a.proposed \
                    and len(a.new) + others >= l:
                step(a._replace(proposed=True), send(msgs, i, "propose", v))
            if coordinator(v) >= l and not a.proposed:
                step(a._replace(proposed=True))
            if a.prepared and not a.accepted and len(a.votes) + others >= l:
                step(a._replace(accepted=True), send(msgs, i, "accept", v))
        return out, moves

    first = Arb(1, 0, True, (1,) * l, frozenset(), False, frozenset(), False,
                False)
    start = (False, (first,) * l, frozenset())
    todo, seen, stuck, good = [start], {start}, 0, True
    while todo:
        s = todo.pop()
        stable, arbs, _ = s
        if stable and all(a.view == target and a.accepted for a in arbs):
            continue
        if not stable and max(a.view for a in arbs) > late:
            continue
        if max(a.view for a in arbs) > target:
            good = False                # somebody left before all accepted
            continue
        out, moves = succ(s)
        stuck += stable and not moves
        for t in out:
            if t not in seen:
                seen.add(t)
                todo.append(t)
    return target, len(seen), good, stuck


def report():
    good = True
    for m, l, beta, tau, late, target in (
            (2, 2, 1, 5, 1, None), (2, 2, 1, 2, 2, None),
            (2, 2, 1, 1, 2, None), (2, 2, 2, 5, 1, None),
            (3, 2, 1, 5, 1, None), (3, 2, 1, 2, 2, None),
            (3, 2, 1, 1, 1, None), (3, 2, 1, 2, 1, 2)):
        res = [explore(m, l, beta, tau, turn, late, target)
               for turn in permutations(range(m)) if l < m or turn[0] == 0]
        want = target is None
        good &= all(x[2] == want and not x[3] for x in res)
        views = sorted({x[0] for x in res})
        print(f"   m={m} l={l} beta={beta} tau={tau}, stable by view {late}, "
              f"{len(res)} orders of coordinators, target view "
              f"{' or '.join(map(str, views))}: {sum(x[1] for x in res)} "
              f"states; all live accept in it in every run for "
              f"{sum(x[2] for x in res)} of {len(res)} orders; stuck states "
              f"{sum(x[3] for x in res)}"
              + "" * want + "   (v * tau = 4 * beta)" * (not want),
              flush=True)
    return good


if __name__ == "__main__":
    print(report())
