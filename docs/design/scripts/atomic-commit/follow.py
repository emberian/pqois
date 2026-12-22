"""Following an instance across changes of its roster.

Part 1, `explore`. The lane of roster.py: participants P1, P2 and one arbiter
R, with confirmations before the commit. One of them, X, hands off up to twice. Every roster is safe by its own
quorum for ever: of n members at most f = (n - 1) // 3 are Byzantine, and the
quorum is n - f. An entry is an epoch with its roster and the closing digest
before it. ("true", e) is an entry of X; ("false", e) is one that a stranger
made up. A stranger's own lane, which names X with a false anchor, can make a
verifier record false entries. Which entry does a verifier start from in the
lane of the others, whose record has a true anchor?

  "newest"   the newest entry it has recorded of X, if later than the anchor
  "number"   the newest entry of a sequence that has one with the anchor's epoch
  "entry"    what it reaches from the anchor itself, entry by entry

`threshold` gives the signers that a certificate of epoch e needs. X's members
certify if enough of them are honest; the Byzantine ones alone certify anything
if they are enough.

Part 2, `judge`. Whom do two receipts of an honest roster convict, when the
roster before it was unsafe and closed with any chain it liked?

Part 3, `closings`. Two forked or closing digests of one roster, with honest
members that sign whatever their rules allow, in any order.

Part 4, `members`. Hand-offs member by member under random schedules.
"""
import random
from collections import deque
from itertools import combinations, combinations_with_replacement, product

from roster import search

C, F, K = "commit", "fail", "confirmed"


def f_of(n):
    return (n - 1) // 3


def quorum(n):
    return n - f_of(n)


def fixed(sizes, margin=0):
    """A number, chosen for the roster of the anchor."""
    return lambda e: quorum(sizes[0]) + margin


def ruled(sizes, margin=0):
    """A rule: the quorum of the epoch and a margin, at most everybody."""
    return lambda e: min(sizes[e - 1], quorum(sizes[e - 1]) + margin)


def explore(x, start, sizes=(4, 4, 4), threshold=None, anchor=1,
            stranger=True):
    threshold = threshold or ruled(sizes)
    last = len(sizes)
    verifiers = tuple(p for p in ("P1", "P2", "R") if p != x)

    def certifies(e):
        return threshold(e) <= sizes[e - 1] - f_of(sizes[e - 1])

    def forges(e):
        return threshold(e) <= f_of(sizes[e - 1])

    def entry(links):
        """links: ("true", e) says that the successor of that entry is
        recorded; ("false", e) that this false entry is."""
        e = anchor
        while ("true", e) in links:
            e += 1
        own = ("true", e)
        false = [e for kind, e in links if kind == "false"]
        if start == "entry" or not false:
            if start == "newest":
                e = max([anchor] + [e + 1 for _, e in links])
                return ("true", e)
            return own
        if start == "number" and anchor not in false:
            return own
        e = max(false)
        true = max([anchor] + [e + 1 for k, e in links if k == "true"])
        return ("false", e) if e > anchor and e >= true else ("true", true)

    def succ(s):
        ep, known, part, dec, late, said = s
        N, P, out = dict(known), dict(part), []

        def mk(ep=ep, N=N, P=P, dec=dec, late=late, said=said):
            return (ep, tuple(sorted(N.items())), tuple(sorted(P.items())),
                    dec, late, said)

        def accepts(v, y, what):
            """said: statement -> the epoch in which it was made"""
            made = dict(said).get((y, what))
            if y != x:
                return made is not None
            kind, e = entry(N[v])
            if kind == "false" or forges(e):
                return True
            return made is not None and (
                made < e or made == e and certifies(e))

        def state(y, what):
            return tuple(sorted(said + (((y, what), ep if y == x else 1),)))

        if ep < last:
            out.append((f"{x} hands off to epoch {ep + 1}", mk(ep=ep + 1),
                        False))
        for v in verifiers:
            def note(link):
                return {**N, v: tuple(sorted(set(N[v]) | {link}))}
            for e in range(1, ep):
                if ("true", e) not in N[v] and certifies(e):
                    out.append((f"{v} records X's hand-off of epoch {e}",
                                mk(N=note(("true", e))), e >= anchor))
            if stranger:
                have = [e for k, e in N[v] if k == "false"]
                for e in range(1, last + 1) if not have else \
                        [max(have) + 1] * (max(have) < last):
                    out.append((f"{v} records a false entry of epoch {e} in a "
                                f"stranger's lane", mk(N=note(("false", e))),
                                False))
        for p, q in (("P1", "P2"), ("P2", "P1")):
            locked, applied = P[p]
            if not locked:
                out.append((f"{p} locks", mk(P={**P, p: (True, "")},
                                             said=state(p, "lock")), False))
            if locked and not applied and accepts(p, q, "lock"):
                out.append((f"{p} confirms", mk(P={**P, p: (True, K)},
                                                said=state(p, K)), True))
            if locked and applied in ("", K):
                for o in (C, F):
                    if accepts(p, "R", o) and (o == F or applied == K):
                        out.append((f"{p} applies {o}",
                                    mk(P={**P, p: (True, o)}), True))
        if not late:
            out.append(("the deadline passes", mk(late=True), True))
        if not dec:
            if not late and all(
                    accepts("R", p, K) for p in ("P1", "P2")):
                out.append(("R decides commit",
                            mk(dec=C, said=state("R", C)), True))
            if late:
                out.append(("R decides fail",
                            mk(dec=F, said=state("R", F)), True))
        return [t for t in out if t[1] != s]

    def check(s, quiet):
        P = dict(s[2])
        got = {o for _, o in P.values() if o in (C, F)}
        if len(got) > 1:
            yield "A1"
        if C in got and not all(k for k, _ in P.values()):
            yield "A2"
        if quiet and any(k and o not in (C, F) for k, o in P.values()):
            yield "A3"

    s0 = (anchor, tuple((v, ()) for v in verifiers),
          (("P1", (False, "")), ("P2", (False, ""))), "", False, ())
    return search(s0, succ, check)


def judge(length=3):
    """Roster 1 is unsafe and closes with every chain over {c, f, -} up to
    `length`, where c and f contradict each other. Roster 2 is honest: one
    chain on top, with at most one of c and f. The judge is shown a receipt of
    roster 2 for c and one for f, and counts statements made in epoch 2.
    Returns, per way to find where epoch 2 began, (cases, honest convicted)."""
    ways = ("not checked", "a hand-off that somebody supplies",
            "heights are labels", "the digest in the certificates")
    cases = 0
    wrong = dict.fromkeys(ways, 0)
    for n in range(1, length + 1):
        for closed in product("cf-", repeat=n):
            for top in product("cf-", repeat=2):
                if "c" in top and "f" in top:
                    continue
                cases += 1
                chain = closed + top
                at = {s: [h for h, x in enumerate(chain) if x == s]
                      for s in "cf"}

                def convicts(begin):
                    return all(any(h >= begin for h in at[s]) for s in "cf")
                wrong[ways[0]] += convicts(0)
                # Another hand-off by the unsafe roster, at any height.
                wrong[ways[1]] += any(convicts(b) for b in range(n + 1))
                # Roster 1 wrote any height it liked beside its statements.
                wrong[ways[2]] += all(at[s] for s in "cf")
                wrong[ways[3]] += convicts(n)
    return cases, wrong


def orders(proper=True, record=True, closed=True):
    """What one honest member of epoch 1 can have signed. The digest before is
    ("Y",), whose last block holds a planted hand-off of this epoch. A digest
    adds blocks to it: "c" a commit, "-" nothing, "X" the hand-off. The member
    is offered digests in any order. It signs one if it extends the last one
    signed (`record`), if no block follows a hand-off (`closed`), and if it
    adds a block to the one before (`proper`). Returns the sets that cannot
    grow."""
    before = ("Y",)
    digests = [before] + [before + t for r in (1, 2)
                          for t in product("c-X", repeat=r)]
    ends, todo, seen = set(), [(before, frozenset())], set()
    while todo:
        last, signed = todo.pop()
        if (last, signed) in seen:
            continue
        seen.add((last, signed))
        more = [d for d in digests if d not in signed
                and (d[:len(last)] == last or not record)
                and ("X" not in d[1:-1] or not closed)
                and (d != before or not proper)]
        if not more:
            ends.add(signed)
        todo += [(d, signed | {d}) for d in more]
    return sorted(ends, key=sorted)


def closings(n, **rules):
    """Two certificates of one roster of n at quorum k, of which a judge says
    that they convict: for digests that are not on one chain, or one ends with
    the hand-off and the other extends it. Every number b of Byzantine
    members, who sign everything, every choice of what each honest one has
    signed, every pair of signer sets. Returns (pairs, fewest convicted, pairs
    that convict an honest member)."""
    k, pairs, few, framed = quorum(n), 0, n, 0

    def ended(d):
        return d[-1] in "XY"

    def convicting(x, y):
        x, y = sorted((x, y), key=len)
        return x != y and (y[:len(x)] != x or ended(x))
    choices = orders(**rules)
    digests = sorted(set().union(*choices))
    tests = [t for t in combinations(digests, 2) if convicting(*t)]
    for b in range(n + 1):
        for honest in combinations_with_replacement(choices, n - b):
            for x, y in tests:
                one, two = (list(range(b)) + [b + i for i, h in
                                              enumerate(honest) if d in h]
                            for d in (x, y))
                if min(len(one), len(two)) < k:
                    continue
                for a in combinations(one, k):
                    for c in combinations(two, k):
                        both = set(a) & set(c)
                        pairs += 1
                        few = min(few, len(both))
                        framed += any(i >= b for i in both)
    return pairs, few, framed


def members(seed, sizes, threshold, bind=True, agree=False, steps=700):
    """Random play, member by member. A finality message is (epoch, carried
    closing digest, chain). Honest members obey (F1) to (F4). A member of a
    later roster follows the hand-offs from the first anchor or from a
    verifier's entry. A roster has at most f Byzantine members while the
    newest entry of a verifier is of its epoch, and any number after that.
    `agree`: honest members of a roster with at most f Byzantine ones decide
    one chain. Returns (two chains counted, honest member convicted, latest
    epoch of a verifier, a joining member misled)."""
    r, last = random.Random(seed), len(sizes)
    cor, signed, at, mine, decided = set(), {}, {}, {}, {}
    ver, counted = {v: (1, ()) for v in "VW"}, []

    def bad(e):
        return sum((e, i) in cor for i in range(sizes[e - 1]))

    def ends(m):
        return m[2][-1][1][0] == "X"

    def accept(at, m):
        return m[0] == at[0] and (m[1] == at[1] or not bind) \
            and len(signed[m]) >= threshold(m[0])

    def sign(who, m):
        signed.setdefault(m, set()).add(who)

    for _ in range(steps):
        a = r.random()
        if a < .1:
            e = r.randint(1, last)
            if bad(e) < f_of(sizes[e - 1]) or all(
                    x[0] > e for x in ver.values()):
                cor.add((e, r.randrange(sizes[e - 1])))
        elif a < .3:
            e = r.randint(1, last)
            known = [m for m in signed if m[0] == e]
            if known and r.random() < .7:
                m = r.choice(known)
            else:
                ended = [m[2] for m in signed if m[0] == e - 1 and ends(m)]
                h = () if e == 1 else r.choice(ended) \
                    if ended and r.random() < .7 else ((e - 1, "Xq"),)
                m = (e, h, h + ((e, r.choice(["a", "b", "Xa", "Xb"])),))
            for w in [w for w in cor if w[0] == e]:
                sign(w, m)
        elif a < .8:
            e = r.randint(1, last)
            w = (e, r.randrange(sizes[e - 1]))
            if w in cor:
                continue
            if w not in at:
                at[w] = r.choice([(1, ())] + [x for x in ver.values()
                                              if x[0] <= e])
            if at[w][0] < e:
                ways = [m for m in signed if ends(m) and accept(at[w], m)]
                if ways:
                    at[w] = (at[w][0] + 1, r.choice(ways)[2])
                continue
            h = at[w][1]
            own = mine.get(w, h)
            if len(own) > len(h) and own[-1][1][0] == "X":
                continue
            if agree and bad(e) <= f_of(sizes[e - 1]):
                d = decided.get((e, h), h)
                if len(d) <= len(own):
                    d = own + ((e, r.choice(["a", "b", "Xa"])),)
                    decided[e, h] = d
            else:
                longer = [m[2] for m in signed if m[:2] == (e, h) and
                          len(m[2]) > len(own) and m[2][:len(own)] == own]
                d = r.choice(longer) if longer else \
                    own + ((e, r.choice(["a", "b", "Xa", "Xb"])),)
            if d[:len(own)] != own or any(
                    x[1][0] == "X" for x in d[len(h):-1]):
                continue
            mine[w] = d
            sign(w, (e, h, d))
        else:
            v = r.choice("VW")
            ways = [m for m in signed if accept(ver[v], m)]
            if ways:
                m = r.choice(ways)
                counted.append(m[2])
                if ends(m) and m[0] < last \
                        and bad(m[0] + 1) <= f_of(sizes[m[0]]):
                    ver[v] = (m[0] + 1, m[2])

    def apart(x, y):
        return x[:len(y)] != y and y[:len(x)] != x
    full = [m for m in signed if len(signed[m]) >= threshold(m[0])]
    framed = any(
        m[0] == n[0] and (apart(m[2], n[2]) or
                          ends(m) and ends(n) and m[2] != n[2])
        and (signed[m] & signed[n]) - cor for m, n in combinations(full, 2))
    true = {x[0]: x[1] for x in ver.values()}
    misled = any(w not in cor and x[0] > 1 and x[0] in true
                 and x[1] != true[x[0]] for w, x in at.items())
    return (any(apart(x, y) for x, y in combinations(set(counted), 2)),
            framed, max(x[0] for x in ver.values()), misled)


def report(runs=6000):
    good = True

    def show(title, want, *args, trace=False, **kw):
        nonlocal good
        n, traces = explore(*args, **kw)
        good &= set(traces) == want
        print(f"   {title}: {n} states; violated: "
              f"{', '.join(sorted(traces)) or 'none'}"
              f"{'' if set(traces) == want else '   UNEXPECTED'}")
        if trace:
            for name, tr in sorted(traces.items()):
                print(f"   {name}:")
                for i, step in enumerate(tr, 1):
                    print(f"    {i}. {step}")

    print("   A stranger's lane names X with a false anchor. Every roster is "
          "safe for ever; three epochs")
    for x, broken in (("R", {"A1"}), ("P1", {"A2"})):
        for anchor in (1, 2):
            for start in ("newest", "number", "entry"):
                show(f"X = {x}, anchor at epoch {anchor}, start from "
                     f"{start}", set() if start == "entry" else broken,
                     x, start, anchor=anchor,
                     trace=(x, start, anchor) == ("R", "newest", 1))
    print("   The rosters change size. At most f Byzantine in each; no "
          "stranger")
    for sizes in ((4, 10), (10, 4), (4, 7, 10), (10, 7, 4)):
        for name, rule in (("fixed number", fixed), ("rule", ruled)):
            for margin in (0, 1):
                k = rule(sizes, margin)
                ks = [k(e) for e in range(1, len(sizes) + 1)]
                forged = any(a <= f_of(n) for a, n in zip(ks, sizes))
                short = any(a > n - f_of(n) for a, n in zip(ks, sizes))
                want = ({"A1"} if forged else set()) | \
                    ({"A3"} if short else set())
                show(f"sizes {sizes}, thresholds {ks} ({name})", want, "R",
                     "entry", sizes=sizes, threshold=k, stranger=False)
    print("   A margin asks for signatures of more than a quorum, so it "
          "blocks if f members are silent.")
    cases, wrong = judge()
    print("   An honest roster after an unsafe one: cases in which two "
          "receipts convict its members, by the\n   way the judge finds the "
          "start of the epoch")
    for way, n in wrong.items():
        good &= (n == 0) == way.startswith("the digest")
        print(f"     {way}: {n} of {cases}")
    for n in (4, 5):
        for text, rules in (
                ("the rules", {}),
                ("a digest that adds no block may be signed",
                 {"proper": False}),
                ("no record of the last digest", {"record": False}),
                ("a chain may go on after its hand-off", {"closed": False})):
            pairs, few, framed = closings(n, **rules)
            good &= few >= f_of(n) + 1 and bool(framed) == bool(rules)
            print(f"   n={n}, two certificates off one chain or past a "
                  f"hand-off, {text}: {pairs} pairs of signer sets, convict "
                  f"at least {few}, an honest member in {framed}")
    print(f"   Member by member, {runs} random schedules each")
    for text, sizes, k, kw, want in (
            ("rosters of 4", (4,) * 4, ruled((4,) * 4), {}, False),
            ("the same, closing digest not checked", (4,) * 4,
             ruled((4,) * 4), {"bind": False}, True),
            ("sizes 4, 10, 4, 7, thresholds by rule", (4, 10, 4, 7),
             ruled((4, 10, 4, 7)), {}, False),
            ("the same, threshold fixed at 3", (4, 10, 4, 7),
             fixed((4, 10, 4, 7)), {"agree": True}, True)):
        res = [members(seed, sizes, k, **kw) for seed in range(runs)]
        two, framed = sum(x[0] for x in res), sum(x[1] for x in res)
        good &= bool(two) == want and not framed
        print(f"     {text}: two chains in {two}; honest member convicted in "
              f"{framed}; a verifier at epoch 3 or later in "
              f"{sum(x[2] > 2 for x in res)}; a joining member misled in "
              f"{sum(x[3] for x in res)}")
    return good


if __name__ == "__main__":
    print(report())
