"""Who two contradictory certificates convict, signer by signer.

An honest member signs along one chain that it executed, so it never signs two
statements that no valid chain contains together. Every choice of Byzantine
count, of what each honest member signed, and of the two signer sets is
enumerated. `lost` honest members restored an old backup and may sign twice.
"""
from itertools import combinations, product


def check(n, k1, k2, lost=0):
    """b -> (pair possible, fewest convicted, an honest member convicted)"""
    out = {}
    for b in range(n + 1):
        byz = set(range(b))
        fewest, framed = None, False
        twice = set(range(b, min(n, b + lost)))
        rest = [i for i in range(n) if i not in byz and i not in twice]
        for choice in product("xy-", repeat=len(rest)):
            both = byz | twice
            x = both | {i for i, c in zip(rest, choice) if c == "x"}
            y = both | {i for i, c in zip(rest, choice) if c == "y"}
            for a in combinations(sorted(x), k1):
                for c in combinations(sorted(y), k2):
                    hit = set(a) & set(c)
                    fewest = len(hit) if fewest is None else min(
                        fewest, len(hit))
                    framed |= not hit <= byz
        out[b] = (fewest is not None, fewest, framed)
    return out


def most(n, k, b):
    """The most pairwise contradictory certificates one roster can issue with
    b Byzantine members: every honest member signs for one of them at most.
    None if there is no limit. Every way to divide the honest members among
    the certificates is enumerated."""
    if b >= k:
        return None

    def divide(left, slots):
        if not slots:
            yield ()
            return
        for x in range(left + 1):
            for rest in divide(left - x, slots - 1):
                yield (x,) + rest
    return max((c for c in range(1, n - b + 1)
                if any(min(d) + b >= k for d in divide(n - b, c))), default=0)
