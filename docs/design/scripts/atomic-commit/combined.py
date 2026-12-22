"""Following an instance: false anchors, late corruption, late joiners and two
hand-offs of one epoch, all in one enumeration.

Participants P1, P2 and one arbiter R. X, one of P1 and R, hands off up to
twice. An entry is (epoch, roster, closing digest before, numbers). N1, N2, N3
are the true rosters, of four members with one Byzantine and quorum 3. Z is a
forger's roster. "h1" is the true closing digest of epoch 1, "x" any other.
"q" stands for the true numbers of the roster, "low" for a false quorum of 1.

Everything the forger can do is enabled:
  - a stranger's lane may name any false entry as its anchor: Z's, a true
    roster with a false digest, a true roster and digest with false numbers;
  - a retired roster is corrupted once every verifier of the lane has recorded
    its successor, and then certifies anything, also a second hand-off;
  - the honest members of a later roster join from any anchor, and are misled
    if a roster on their way is corrupted;
  - successors are recorded in any order and in any lane.

Links that neither a walk of the lane nor the fence reads are not stored: they
change nothing. The honest members of a roster join together.

fence=False    a retired roster may be corrupted at any time
bind=False     a certificate counts whatever closing digest it carries
numbers=False  entries that differ only in their numbers are one entry
serving=False  X = P1 has an unsafe second roster while it serves, and no
               verifier of the lane counts a certificate of it
"""
from roster import search

C, F, K = "commit", "fail", "confirmed"
LAST = 3


def true(e):
    return e, f"N{e}", f"h{e - 1}", "q"


def false_successors(e):
    return (e + 1, "Z", "x", "q"), (e + 1, f"N{e + 1}", "x", "q")


def explore(x, anchor=1, fence=True, bind=True, numbers=True, serving=True,
            arbiter_unsafe=False):
    verifiers = tuple(v for v in ("P1", "P2", "R") if v != x)

    # State: epoch of X; corrupted rosters; per later roster "", "true" or
    # "false": the history its honest members have joined; per verifier the
    # recorded successors; per participant (locked, confirmed or the outcome
    # applied); the decisions of
    # R; statements with the epoch in which they were made.
    def forged(s, entry):
        """Can the forger have any certificate that counts under the entry?"""
        (e, roster, digest, q), camps = entry, s[2]
        if roster == "Z" or q == "low" or e in s[1]:
            return True
        return (digest == "x" or not bind) and e > 1 \
            and camps[e - 2] == "false"

    def keep(d):
        used = {}
        for e in range(anchor, LAST):
            k = true(e)
            while k in d and k not in used:
                used[k] = d[k]
                k = d[k]
        return tuple(sorted(used.items()))

    def accepts(s, i, what):
        """(V2) at verifier i for a statement of X"""
        store, made = dict(s[3][i]), dict(s[6]).get(what)
        walk = [true(anchor)]
        while walk[-1] in store:
            walk.append(store[walk[-1]])
        newest = walk[-1]
        if forged(s, newest) or newest == true(newest[0]) \
                and made == newest[0]:
            return True
        return any(b[2] == "x" or a == true(a[0]) and made == a[0]
                   for a, b in zip(walk, walk[1:]))

    def succ(s):
        now, cor, camps, stores, parts, dec, said = s
        out = []

        def add(label, **new):
            t = dict(now=now, cor=cor, camps=camps, stores=stores,
                     parts=parts, dec=dec, said=said)
            t.update(new)
            out.append((label, tuple(t.values()), False))

        def works(e):
            return e == 1 or camps[e - 2] == "true"

        def put(t, i, v):
            return t[:i] + (v,) + t[i + 1:]

        if now < LAST and works(now):
            add(f"{x} hands off epoch {now}", now=now + 1)
        for e in range(1, now):
            if e not in cor and (not fence or e < anchor or all(
                    true(e) in dict(st) for st in stores)):
                add(f"retired roster {e} is corrupted", cor=cor | {e})
        for e in range(2, now + 1):
            if not camps[e - 2]:
                add(f"roster {e} joins", camps=put(camps, e - 2, "true"))
                if any(c < e for c in cor):
                    add(f"roster {e} is misled",
                        camps=put(camps, e - 2, "false"))
        for i, v in enumerate(verifiers):
            store = dict(stores[i])

            def record(k, b, how=""):
                if k not in store and keep({**store, k: b}) != stores[i]:
                    add(f"{v} records {b} after {k}{how}",
                        stores=put(stores, i, keep({**store, k: b})))
            for e in range(1, LAST):
                if e < now:
                    record(true(e), true(e + 1))
                keys = [true(e), (e, "Z", "x", "q"), (e, f"N{e}", "x", "q")]
                for k in [k for k in keys if forged(s, k)]:
                    for b in false_successors(e):
                        record(k, b, ", forged")
                if e <= now:            # one Byzantine member signs this one
                    k = true(e)[:3] + ("low" if numbers else "q",)
                    for b in false_successors(e):
                        record(k, b, ", in a stranger's lane whose anchor has "
                                     "a false quorum")

        def shown(p, what):
            """Does p accept the statement, whoever made it?"""
            y = "R" if what in (C, F) else what[1]
            if y == x:
                return accepts(s, verifiers.index(p), what)
            return what in dict(said) or arbiter_unsafe and y == "R"

        def when(p):
            return now if p == x else 1
        for j, p in enumerate(("P1", "P2")):
            q, (locked, applied) = ("P2", "P1")[j], parts[j]
            if p == x and not serving and now > 1:
                for o in (C, F):
                    if applied != o:
                        add(f"the unsafe serving roster of {p} applies {o}",
                            parts=put(parts, j, (True, o)))
            if p == x and not works(now):
                continue
            if not locked:
                add(f"{p} locks", parts=put(parts, j, (True, "")),
                    said=said | {(("lock", p), when(p))})
            elif not applied and shown(p, ("lock", q)):
                add(f"{p} confirms", parts=put(parts, j, (True, K)),
                    said=said | {((K, p), when(p))})
            if locked and applied in ("", K):
                for o in (C, F):
                    if shown(p, o) and (o == F or applied == K):
                        add(f"{p} applies {o}", parts=put(parts, j, (True, o)))
        if not dec and (x != "R" or works(now)):
            if all(shown("R", (K, p)) for p in ("P1", "P2")):
                add("R decides commit", dec=C, said=said | {(C, when("R"))})
            add("R decides fail", dec=F, said=said | {(F, when("R"))})
        return out

    def check(s, quiet):
        got = {o for _, o in s[4] if o in (C, F)}
        if len(got) > 1 and not arbiter_unsafe:
            yield "A1"
        if C in got and not all(locked for locked, _ in s[4]):
            yield "A2"

    start = (1, frozenset(), ("",) * (LAST - 1), ((), ()),
             ((False, ""), (False, "")), "", frozenset())
    return search(start, succ, check)


def report():
    good = True

    def show(title, want, *args, trace=False, **kw):
        nonlocal good
        n, traces = explore(*args, **kw)
        good &= set(traces) == want
        print(f"   {title}: {n} states; violated: "
              f"{', '.join(sorted(traces)) or 'none'}"
              f"{'' if set(traces) == want else '   UNEXPECTED'}")
        for name, tr in sorted(traces.items()) if trace else ():
            print(f"   {name}:")
            for i, step in enumerate(tr, 1):
                print(f"    {i}. {step}")
    for x in ("R", "P1"):
        for anchor in (1, 2):
            show(f"X = {x}, anchor at epoch {anchor}, the rules", set(), x,
                 anchor)
    show("X = P1, the arbiter unsafe, validity only", set(), "P1",
         arbiter_unsafe=True)
    for x, bad in (("R", {"A1"}), ("P1", {"A2"})):
        show(f"X = {x}, entries without the numbers of the roster", bad, x,
             numbers=False, trace=True)
    show("X = R, retired rosters corrupted at any time", {"A1"}, "R",
         fence=False)
    show("X = R, closing digest not checked", {"A1"}, "R", bind=False)
    show("X = P1, its second roster unsafe while it serves, nobody in the "
         "lane counts under it", {"A1", "A2"}, "P1", serving=False, trace=True)
    return good


if __name__ == "__main__":
    print(report())
