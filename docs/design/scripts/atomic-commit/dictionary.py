"""What an instance keeps for ever, under a root that it may have inherited.

An honest roster takes over a root from an unsafe one, which may have built any
structure under it. The roster inserts a key along a path that a requester
brings, and later meets a request that claims the key is absent. Hashes are
modelled as terms: two are equal only if they were made from the same parts.

`linked`: leaves in the order of their keys, each with the next key. A leaf
(a, b) with a < k < b shows that k is absent.
`placed`: a binary tree in which the bits of the key say where its leaf is.
"""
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
    return good


if __name__ == "__main__":
    print(report())
