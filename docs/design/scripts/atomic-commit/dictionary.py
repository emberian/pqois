"""What an instance keeps for ever, under a root that it may have inherited.

An honest roster takes over a root from an unsafe one, which may have built any
structure under it. The roster inserts a key along a path that a requester
brings, and later meets a request that claims the key is absent. Hashes are
modelled as terms: two are equal only if they were made from the same parts.

`linked`: leaves in the order of their keys, each with the next key. A leaf
(a, b) with a < k < b shows that k is absent.
`placed`: a binary tree in which the bits of the key say where its leaf is.

`inherited`: one participant with one object, three lanes that name it (T and U
on version 1, V on version 2), the exit, and every final certificate at hand.
An honest roster starts from every state that an unsafe one may have left. Is a
contradictory pair ever on its chain?
`blocks`: the tree of the blocks, inherited with leaves planted beyond the
stated number of blocks.
"""
from collections import deque
from itertools import combinations, product

EMPTY, HERE = "empty", "here"


def linked(keys=6, most=3):
    """All sets of at most `most` planted leaves over 0..keys. Returns (cases,
    cases in which a key shown absent and then inserted is shown absent
    again)."""
    leaves = [(a, b) for a in range(keys) for b in range(a + 1, keys + 1)]
    cases = wrong = 0
    for r in range(1, most + 1):
        for planted in combinations(leaves, r):
            for k in range(1, keys):
                for low in planted:
                    if not low[0] < k < low[1]:
                        continue
                    cases += 1
                    now = set(planted) - {low} | {(low[0], k), (k, low[1])}
                    wrong += any(a < k < b for a, b in now)
    return cases, wrong


def fold(key, leaf, path):
    """The root over `leaf` at the place of `key`. path[0] is the lowest."""
    node = leaf
    for i, side in enumerate(path):
        node = ("n", side, node) if key >> i & 1 else ("n", node, side)
    return node


def paths(key, root, depth):
    """Every (leaf, path) at the place of `key` that verifies against the
    root. The root is a term, so there is at most one."""
    node, path = root, []
    for i in reversed(range(depth)):
        if not (isinstance(node, tuple) and node[0] == "n"):
            return []
        path.insert(0, node[1 + (~key >> i & 1)])
        node = node[1 + (key >> i & 1)]
    return [(node, tuple(path))]


def placed(depth=3):
    """Every tree whose nodes at each level are proper or replaced by junk.
    Returns as `linked`."""
    def trees(d):
        if d == 0:
            return [EMPTY, HERE, "junk"]
        below = trees(d - 1)
        return [("n", a, b) for a, b in product(below, repeat=2)] + ["junk"]
    cases = wrong = 0
    for root in trees(depth):
        for key in range(2 ** depth):
            for leaf, path in paths(key, root, depth):
                if leaf != EMPTY:
                    continue
                cases += 1
                after = fold(key, HERE, path)
                wrong += any(x == EMPTY for x, _ in paths(key, after, depth))
    return cases, wrong


def refusals(strangers, rule):
    """Somebody founds `strangers` lanes on an object of their own, with a
    version and a last height that are never reached, and freezes each.
    Returns what the instance holds in its state: `table` keeps one hash per
    refused lane until its version has passed or its last height is reached,
    `root` keeps one root. Also whether each lane still counts as refused."""
    never, height, version = 10 ** 9, 1000, 0
    if rule == "table":
        table = {}
        for t in range(strangers):
            table[t] = (never, never)
        table = {t: x for t, x in table.items()
                 if version <= x[0] and height < x[1]}
        return len(table), all(t in table for t in range(strangers))
    depth = max(1, strangers.bit_length())
    empty = [EMPTY]
    for _ in range(depth):
        empty.append(hash(("n", empty[-1], empty[-1])))
    nodes, root = {}, empty[-1]     # nodes: held by whoever serves the entries

    def path(t):
        return [nodes.get((i, (t >> i) ^ 1), empty[i]) for i in range(depth)]

    def up(t, leaf, side):
        out = [leaf]
        for i, x in enumerate(side):
            out.append(hash(("n", x, out[-1]) if t >> i & 1
                            else ("n", out[-1], x)))
        return out
    for t in range(strangers):
        side = path(t)
        assert up(t, EMPTY, side)[-1] == root
        for i, x in enumerate(up(t, HERE, side)):
            nodes[i, t >> i] = x
        root = nodes[depth, 0]
    return 1, all(up(t, HERE, path(t))[-1] == root for t in range(strangers))


OF = {"T": 1, "U": 1, "V": 2}


def contradictory(said):
    for t in OF:
        ins = {o for k, u, o in said if k == "In" and u == t}
        if len(ins) > 1 or ins and ("Out", t, "") in said:
            return True
        if ins and any(k == "Exited" and u == t for k, u, _ in said):
            return True
    return ("Locked", "T", "") in said and ("Locked", "U", "") in said


def inherited(overwrite=True, always=True, exact=True):
    """overwrite: an application writes its lane over whatever entry its
    version has. always: a freeze that is no freeze of a lock records the
    refusal, also if another operation is recorded for the version. exact: an
    application needs the object at the version that the lane names; without
    this check it adds one to the version it finds. Returns (inherited states,
    states, a contradictory pair occurs, inherited states in which T has a
    lock and nobody can order an application or an exit)."""
    todo, seen = deque(), set()
    for ver, lock, frozen, c1, c2, r1, r2 in product(
            range(4), (None, "T", "U", "V"), (False, True),
            (None, "T", "U", "other"), (None, "V", "other"),
            (False, True), (False, True)):
        refused = frozenset(t for t, r in (("T", r1), ("U", r2)) if r)
        s = (ver, lock, frozen, (c1, c2), refused, True, frozenset())
        seen.add(s)
        todo.append(s)
    first, bad, stuck = len(seen), False, 0

    def consume(used, v, t):
        if v not in (1, 2) or used[v - 1] and not overwrite:
            return used
        return used[:v - 1] + (t,) + used[v:]
    while todo:
        s = todo.popleft()
        ver, lock, frozen, used, refused, low, said = s
        if contradictory(said):
            bad = True
            continue
        out = [(ver, lock, frozen, used, refused, False, said)]
        ends = False
        if lock is None and ver < 3:
            out.append((ver + 1, None, False, consume(used, ver, "other"),
                        refused, low, said))
        for t, v in OF.items():
            free = lock is None and ver == v and low and t not in refused
            if free:
                out.append((ver, t, False, used, refused, low,
                            said | {("Locked", t, "")}))
                out.append((v + 1, None, False, consume(used, v, t), refused,
                            low, said | {("In", t, "fail")}))
            if lock == t and (ver == v or not exact) \
                    and (frozen or t not in refused):
                for o in ("commit", "fail"):
                    ends = True
                    out.append((ver + 1, None, False, consume(used, v, t),
                                refused, low, said | {
                                    ("Exited" if frozen else "In", t, o)}))
            if lock == t:
                ends |= ver == v
                out.append((ver, t, True, used, refused, low,
                            said | {("Out", t, "")}))
            elif used[v - 1] != t:
                note = always or used[v - 1] is None
                out.append((ver, lock, frozen, used,
                            refused | {t} if note else refused, low,
                            said | {("Out", t, "")}))
        stuck += lock is not None and not ends and not said and low
        for u in out:
            if u not in seen:
                seen.add(u)
                todo.append(u)
    return first, len(seen), bad, stuck


def blocks(size=8, counted=True):
    """An unsafe roster closes with a tree of blocks that states `start` of
    them and holds "fail" at any later positions. An honest roster adds one
    block after the other, the first with "commit". `counted`: a path to a
    position that the digest does not count proves nothing. Returns (cases,
    cases in which paths under one digest show both, after the start)."""
    cases = wrong = 0
    for start in range(size - 1):
        later = range(start, size)
        for planted in product((False, True), repeat=len(later)):
            tree = {p: "fail" for p, x in zip(later, planted) if x}
            for n in range(start + 1, size + 1):
                tree[n - 1] = "commit" if n == start + 1 else "-"
                shown = {tree.get(p) for p in range(start, size)
                         if p < n or not counted}
                cases += 1
                wrong += {"commit", "fail"} <= shown
    return cases, wrong


def report():
    good = True
    for text, (cases, wrong), want in (
            ("linked leaves in order, any planted set of up to 3", linked(),
             True),
            ("the key gives the place, any planted tree of depth 3", placed(),
             False)):
        good &= bool(wrong) == want
        print(f"   {text}: {cases} insertions, the key is shown absent "
              f"afterwards in {wrong}")
    for rule in ("table", "root"):
        sizes = {n: refusals(n, rule) for n in (10, 100, 1000)}
        good &= all(x == ((n if rule == "table" else 1), True)
                    for n, x in sizes.items())
        print(f"   refusals of a stranger's lanes, kept as a {rule}: hashes "
              f"in the state { {n: x[0] for n, x in sizes.items()} }")
    for text, kw, want in (
            ("the rules", {}, False),
            ("an application leaves an entry that is there",
             {"overwrite": False}, True),
            ("no refusal kept if another operation has the version",
             {"always": False}, True),
            ("an application at whatever version the object has",
             {"exact": False}, True)):
        first, states, bad, stuck = inherited(**kw)
        good &= bad == want
        print(f"   an object from every inherited state, {text}: {first} "
              f"inherited, {states} states; a contradictory pair: {bad}"
              + f"; locked for good in {stuck} of the inherited" * (not kw))
    for counted in (False, True):
        cases, wrong = blocks(counted=counted)
        good &= bool(wrong) != counted
        print(f"   blocks planted beyond the stated number, positions "
              f"{'checked' if counted else 'not checked'} against it: {cases} "
              f"digests, commit and fail both shown under {wrong}")
    return good


if __name__ == "__main__":
    print(report())
