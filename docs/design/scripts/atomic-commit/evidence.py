"""Evidence when commit and fail of one lane were certified by two rosters.

Part 1, `across`. The first arbiter has three epochs of one or two blocks. A
block holds "c" (commit), "f" (fail) or "-". A closing digest is the chain and
the record of the lane in the state, which an unsafe roster may claim at will.
Every roster is honest or unsafe. An unsafe one closes with any blocks and
certifies one more digest beside the closing one. The judge sees the two
certificates, the closing digests, paths to blocks, and the record of the lane
under each closing digest. It executes nothing.

Part 2, `numbers`. An unsafe roster names its successor's size, quorum and
fault bound. How many members do two quorums of that successor convict?

Part 3, `stated`. The hand-off states a size, and the list of keys has another
number of distinct members. The stated numbers pass 2q - n > f.
"""
from itertools import product


def after(record, height, blocks, deadline):
    """The record after valid blocks, or None if one is not valid."""
    for b in blocks:
        if b != "-" and (record or (b == "c") != (height < deadline)):
            return None
        record, height = record or b == "c", height + 1
    return record


def judge(commit, fail, closed, deadline):
    """commit, fail: (epoch, digest, height). Returns the convicted epoch."""
    for e, digest, _ in (commit, fail):
        if digest != closed[e][0][:len(digest)]:
            return e                    # forked, or went on after the closing
    (e, _, h), (g, _, k) = commit, fail
    if e == g:
        return e                        # two statements of one roster
    if g < e:                           # one of the two heights is wrong
        return e if h >= deadline else g
    for a in range(e, g):
        if not closed[a][1]:
            return a                    # its state lost the record
    return g                            # it had the record and certified fail


def across(epochs=3):
    """Returns (pairs, pairs in which an honest roster is convicted, pairs in
    which commit is on the inherited chain and the later roster, which
    certified fail, is honest)."""
    blocks = [t for r in (1, 2) for t in product("-cf", repeat=r)]
    pairs = framed = innocent = 0

    def closings(honest, deadline, sofar):
        if len(sofar) == epochs:
            yield sofar
            return
        chain, record = sofar[-1] if sofar else ((), False)
        for t in blocks:
            if honest[len(sofar)]:
                r = after(record, len(chain), t, deadline)
                claims = () if r is None else (r,)
            else:
                claims = (False, True)
            for r in claims:
                yield from closings(honest, deadline,
                                    sofar + [(chain + t, r)])
    for deadline in range(1, epochs + 2):
        for honest in product((False, True), repeat=epochs):
            for closed in closings(honest, deadline, []):
                said = {"c": [], "f": []}
                for e, (chain, _) in enumerate(closed):
                    before = closed[e - 1][0] if e else ()
                    for d in {chain} | (set() if honest[e] else
                                        {before + t for t in blocks}):
                        for h in range(len(before), len(d)):
                            if d[h] != "-":
                                said[d[h]].append((e, d, h))
                for c, f in product(said["c"], said["f"]):
                    pairs += 1
                    e = judge(c, f, closed, deadline)
                    framed += honest[e]
                    innocent += c[0] < f[0] and honest[f[0]] \
                        and c[1] == closed[c[0]][0][:len(c[1])]
    return pairs, framed, innocent


def numbers(most=13):
    """Every size, quorum and fault bound up to `most` members. Returns, for
    all of them and for those with 2q - n > f: (cases, cases in which two
    quorums can share f members or fewer)."""
    out = []
    for checked in (False, True):
        cases = [(n, q, f) for n in range(1, most + 1)
                 for q in range(1, n + 1) for f in range(n)
                 if not checked or 2 * q - n > f]
        out.append((len(cases), sum(
            len(set(range(q)) & set(range(n - q, n))) <= f
            for n, q, f in cases)))
    return out


def stated(most=13):
    """Every number k of distinct keys in the list and every stated size n,
    quorum q and fault bound f with q <= n and 2q - n > f, up to `most`. A
    certificate is q distinct signers from the list. Returns, for lists of any
    length and for those with k = n: (cases, cases in which two certificates
    can share f signers or fewer, cases in which there is no certificate)."""
    out = []
    for counted in (False, True):
        cases = [(k, n, q, f) for k in range(1, most + 1)
                 for n in range(1, most + 1) for q in range(1, n + 1)
                 for f in range(n) if 2 * q - n > f and (k == n or not counted)]
        possible = [(k, q, f) for k, n, q, f in cases if q <= k]
        out.append((len(cases), sum(
            len(set(range(q)) & set(range(k - q, k))) <= f
            for k, q, f in possible), len(cases) - len(possible)))
    return out


def report():
    pairs, framed, innocent = across()
    print(f"   Commit and fail of one lane, three rosters, each honest or "
          f"unsafe: {pairs} pairs of receipts;\n   somebody convicted in "
          f"each, an honest roster in {framed}. An honest roster certified "
          f"fail after an\n   inherited chain with commit in {innocent}")
    (a, x), (b, y) = numbers()
    print(f"   Numbers of a roster, up to 13 members: two quorums can share "
          f"f or fewer in {x} of {a} choices;\n   with 2q - n > f required, "
          f"in {y} of {b}")
    (c, u, none), (d, v, none2) = stated()
    seven = len(set(range(3)) & set(range(4, 7)))
    print(f"   A size that the hand-off states, 2q - n > f, any number of "
          f"keys in the list up to 13: two\n   certificates can share f "
          f"signers or fewer in {u} of {c} choices, and none exists in "
          f"{none}; with\n   the keys counted, in {v} of {d}, and none "
          f"exists in {none2}. Seven keys stated as n = 4, q = 3, f = 1:\n"
          f"   two quorums share {seven}")
    return not framed and innocent > 0 and x > 0 and not y \
        and u > 0 and not v and not none2 and not seven


if __name__ == "__main__":
    print(report())
