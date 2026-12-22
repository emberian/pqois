"""Certificates across a change of the arbiter's roster.

One lane, both participants already locked, one arbiter that is safe in both
epochs while each roster serves. After the hand-off from epoch 1 to epoch 2
the retired roster may be corrupted and then certifies anything in its own
name. The question is when a participant may still accept epoch 1.

  rule "none"   a participant accepts either epoch at any time
  rule "track"  a participant that has recorded the hand-off refuses epoch 1
  rule "fence"  as "track", and the retired roster stays honest until every
                participant holding a lock on the arbiter recorded the hand-off
"""
from collections import deque

C, F = "commit", "fail"


def steps(rule, s):
    certs, epoch, dec, tracked, bad, applied = s
    done = dict(applied)
    for o in (C, F):
        if dec is None:
            yield f"epoch {epoch} decides {o}", (
                certs | {(epoch, o)}, epoch, o, tracked, bad, applied)
        if bad and (1, o) not in certs:
            yield f"retired roster certifies {o}", (
                certs | {(1, o)}, epoch, dec, tracked, bad, applied)
    if epoch == 1:
        yield "hand-off to epoch 2", (certs, 2, dec, tracked, bad, applied)
    if epoch == 2 and dec and (2, dec) not in certs:
        yield f"epoch 2 certifies the recorded {dec}", (
            certs | {(2, dec)}, epoch, dec, tracked, bad, applied)
    if epoch == 2 and not bad and (rule != "fence" or tracked == {1, 2}):
        yield "retired roster is corrupted", (
            certs, epoch, dec, tracked, True, applied)
    for p in (1, 2):
        if epoch == 2 and p not in tracked and rule != "none":
            yield f"P{p} records the hand-off", (
                certs, epoch, dec, tracked | {p}, bad, applied)
        if p in done:
            continue
        for e, o in sorted(certs):
            if e == 1 and p in tracked or \
                    e == 2 and rule != "none" and p not in tracked:
                continue
            yield f"P{p} applies {o} on an epoch-{e} certificate", (
                certs, epoch, dec, tracked, bad, applied | {(p, o)})


def explore(rule):
    s0 = (frozenset(), 1, None, frozenset(), False, frozenset())
    parent, todo, first, n = {s0: None}, deque([s0]), None, 0
    while todo:
        s = todo.popleft()
        n += 1
        if first is None and len({o for _, o in s[5]}) > 1:
            first = s
        for label, t in steps(rule, s):
            if t not in parent:
                parent[t] = (s, label)
                todo.append(t)
    path = []
    while first and parent[first]:
        first, label = parent[first]
        path.append(label)
    return n, path[::-1]
