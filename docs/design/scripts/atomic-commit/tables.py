"""Fill the numbers of the paper's tables of runs from run.out.

Usage: python3 -I tables.py [FILE]

Reads run.out and tables.in.tex from this directory. Every <KEY> of the template is
replaced by a number computed here from named lines of run.out. The result goes to FILE
if one is given. The standard output lists each number with the lines it comes from.
"""
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


def sections(text):
    """The lines of each numbered section, and of each lettered subsection."""
    out, main, sub = {}, None, None
    for line in text.splitlines():
        if m := re.match(r"(\d+)([a-z]?)\. ", line):
            main, sub = m[1], m[2] and m[1] + m[2]
        for name in {main, sub} - {None, ""}:
            out.setdefault(name, []).append(line)
    return out


class Tables:
    def __init__(self, text):
        self.sec, self.value, self.source = sections(text), {}, {}

    def lines(self, section, *patterns, count=None):
        """The lines of a section that match one of the patterns."""
        found = [x for x in self.sec[section]
                 if any(re.search(p, x) for p in patterns)]
        if not found or count and len(found) != count:
            sys.exit(f"section {section}, {patterns}: {len(found)} lines")
        return found

    def put(self, key, value, section, lines):
        self.value[key] = value
        self.source[key] = f"section {section}: " + (
            lines[0].strip() if len(lines) == 1 else f"sum over {len(lines)} lines")

    def total(self, key, section, pattern, lines, first=False):
        """The sum of a number over lines; `pattern` has one group."""
        nums = []
        for x in lines:
            found = re.findall(pattern, x)
            if len(found) != 1 and not (first and found):
                sys.exit(f"{key}: {pattern} matches {len(found)} times in {x}")
            nums.append(int(found[0]))
        self.put(key, sum(nums), section, lines)

    def states(self, row, section, *patterns, count=None, n=None):
        """Row with states summed, and assignments: `n`, "sum", or one a line."""
        ls = self.lines(section, *patterns, count=count)
        self.total(row + ".s", section, r"(\d+) states", ls, first=True)
        if n == "sum":
            self.total(row + ".n", section, r"(\d+) assignments", ls)
        else:
            self.put(row + ".n", len(ls) if n is None else n, section, ls)


def compute(text):
    t = Tables(text)
    st, tot, ln = t.states, t.total, t.lines

    # Protocol, cooperative termination
    st("B", "1", r"k=\d m=\d: ", count=6, n="sum")
    st("O", "1", "arbiters = first participants", count=5, n="sum")
    st("N", "2", r"k=\d m=\d: ", count=5)
    st("E1", "3", r"^   vector, k=\d, m=1", count=2, n="sum")
    st("E3", "3", r"^   vector, k=\d, m=2", count=2, n="sum")
    st("E4", "3", r"^   X, k=\d, m=1", count=2, n="sum")
    st("X", "10", r"^   (chain|exit), k=\d, m=\d: ", count=8, n="sum")
    for row, sub in dict(
            E2="3a", E0="3b", E5="5k", V1="5f", L1="5a", I1="5b", I2="5c",
            I3="5d", C1="5e", P1="5g", Q1="5h", Q2="5i", Q3="5j", Y1="6a",
            Y2="6b", Y3="6c", D1="4c", D2="4d", D3="4i", D4="4j", D5="4k",
            D6="4l", D7="4f", S1="7a", S2="7b", S3="7c", S4="7d", S5="7e",
            S6="7f").items():
        t.put(row + ".n", 1, sub, ln(sub, r"^  states \d+", count=1))
        tot(row + ".s", sub, r"^  states (\d+)", ln(sub, r"^  states \d+", count=1))
    for row, pattern in dict(
            E7="refusals dropped when the version changes, all safe",
            E8="a refusal kept until the last height",
            E6="k=3, P2 unsafe, P3 dead",
            E9="the present owner may freeze",
            E10="only the owner that the record names may",
            P2="the first of 2 arbiters forgets",
            F1="fail does not check", F2="one holder, the owner reuses",
            J0="fail applied only to a locked one",
            J1="^   jointly held object, all safe",
            J3="fail after the last height only if",
            J4="two holders, the owner reuses", J5="the first holder unsafe",
            J2="jointly held object with the exit").items():
        st(row, "10", pattern, count=1)
    st("J6", "10", "jointly held object, every unsafe", count=1, n="sum")
    st("F3", "10", "every guard checks", "no fail on a free object after",
       count=2)

    # One object in two transactions, both held by I and E
    ls = t.sec["10"]
    head = [i for i, x in enumerate(ls) if "arbiters R1, R2; held by I+E" in x]
    joint = [ls[i + 1] for i in head]
    tot("D9.n", "10", r"(\d+) assignments", joint)
    tot("D9.s", "10", r"(\d+) states", joint)
    i, = [i for i, x in enumerate(ls) if "R1 in both lanes" in x
          and "held by I;" in x and "second version 1" in x]
    t.put("D8.n", 1, "10", [ls[i + 1]])
    tot("D8.s", "10", r"with only I unsafe (\d+)", [ls[i + 1]])

    # Handovers
    st("H1", "8", r"\(a\) rule none", count=1)
    st("H2", "8", r"\(a\) rule track", count=1)
    st("H3", "8", r"\([ab]\) rule fence", count=2)
    st("H4", "8", r"\([ab]\) rule window", count=2)
    st("H5", "8", r"\(d\) rule (fence|window)", count=2)
    st("H6", "8", r"protect verifiers: ", count=2)
    st("H7", "8", r"protect next: ", count=2)
    st("H8", "8", r"protect later: ", count=2)
    st("H9", "8", r"closing digest in the signed bytes: ", count=2)
    st("H10", "13", "start from newest", count=4)
    st("H11", "13", "start from number", count=4)
    st("H12", "13", "start from entry", count=4)
    st("H13", "13", r"thresholds \[3, 3(, 3)?\] \(fixed", count=2)
    st("H14", "13", r"thresholds \[7, 7(, 7)?\] \(fixed", count=2)
    st("H15", "13", r"thresholds \[(3, 7|7, 3|3, 5, 7|7, 5, 3)\] \(rule",
       count=4)
    each = int(re.search(r"(\d+) random schedules each",
                         ln("13", "random schedules each")[0])[1])
    t.put("H16.each", each, "13", ln("13", "random schedules each"))
    t.put("H16.n", 2 * each, "13", ln("13", "random schedules each"))
    tot("H16.digest", "13", r"two chains in (\d+)",
        ln("13", "closing digest not checked: two chains", count=1))
    tot("H16.fixed", "13", r"two chains in (\d+)",
        ln("13", "threshold fixed at 3: two chains", count=1))
    st("H17", "15", "the rules: ", "validity only: ", count=5)
    st("H18", "15", "entries without the numbers", count=2)
    st("H19", "15", "corrupted at any time", "closing digest not checked",
       count=2)
    st("H20", "15", "second roster unsafe", count=1)

    # Evidence
    for row, pattern in (("G1", "not checked: "), ("G2", "supplies: "),
                         ("G3", "are labels: "), ("G4", "in the certificates: ")):
        ls = ln("13", r"^     .*" + pattern + r"\d+ of", count=1)
        tot(row + ".bad", "13", r"(\d+) of \d+", ls)
        tot(row + ".n", "13", r"\d+ of (\d+)", ls)
    pairs = r"two certificates off one chain"
    ls = ln("13", pairs, count=8)
    rules = [x for x in ls if "the rules" in x]
    broken = [x for x in ls if "the rules" not in x]
    tot("G5.n", "13", r"(\d+) pairs", rules)
    tot("G6.n", "13", r"(\d+) pairs", broken)
    tot("G6.bad", "13", r"honest member in (\d+)", broken)
    one = " ".join(x.strip() for x in t.sec["16"])
    for key, pattern in {
            "G7.n": r"unsafe: (\d+) pairs of receipts",
            "G8.bad": r"f or fewer in (\d+) of \d+ choices; with 2q",
            "G8.n": r"f or fewer in \d+ of (\d+) choices; with 2q",
            "G8.valid": r"required, in 0 of (\d+)",
            "G9.bad": r"signers or fewer in (\d+) of",
            "G9.n": r"signers or fewer in \d+ of (\d+)",
            "G9.valid": r"keys counted, in 0 of (\d+)"}.items():
        found = re.search(pattern, one)
        t.put(key, int(found[1]), "16", [found[0]])

    # Inherited state
    for row, pattern in (("K1", "linked leaves"), ("K2", "the key gives")):
        ls = ln("14", pattern, count=1)
        tot(row + ".n", "14", r"(\d+) insertions", ls)
        tot(row + ".bad", "14", r"afterwards in (\d+)", ls)
    ls = ln("14", "refusals of a stranger", count=2)
    t.put("K3.n", sum(len(re.findall(r"\d+: \d+", x)) for x in ls), "14", ls)
    tot("K3.max", "14", r"(\d+): \d+\}", ls[:1])
    ls = ln("14", "from every inherited state", count=4)
    st("K4", "14", "from every inherited state", count=4)
    tot("K4.initial", "14", r": (\d+) inherited", ls[:1])
    ls = ln("14", "blocks planted", count=2)
    tot("K5.n", "14", r"(\d+) digests", ls)
    tot("K5.each", "14", r"(\d+) digests", ls[:1])
    tot("K5.bad", "14", r"shown under (\d+)", ls[:1])

    # The trade-off and the view protocol
    tot("T1.n", "11", r"(\d+) protocols", ln("11", "with a committing run",
                                             count=9))
    st("T2", "11", "arbiters safe, 3 views", count=10)
    ls = ln("11", "aimed schedule", r"^     \d+ (random|unsafe) schedules",
            count=4)
    t.put("T3.n", sum(int((re.match(r"     (\d+) ", x) or [0, 1])[1])
                      for x in ls), "11", ls)
    ls = ln("12", r"beta=\d: \d+; ", count=11)
    tot("T4.n", "12", r"(\d+) choices", ls)
    tot("T4.s", "12", r"(\d+) states", ls)
    ls = ln("12", "accepted by all live in", count=11)
    tot("T5.n", "12", r"(\d+) schedules", ls)
    tot("T5.views", "12", r"all live in (\d+)", ls)
    ls = ln("12", "may be proposed", count=2)
    tot("T6.n", "12", r"of (\d+) schedules", ls)
    tot("T6.none", "12", r"(\d+) of \d+", ls[:1])
    tot("T6.each", "12", r"of (\d+) schedules", ls[:1])
    tight = [x for x in ln("17", "orders of coordinators") if "4 * beta)" in x]
    enough = [x for x in ln("17", "orders of coordinators")
              if "4 * beta)" not in x]
    for row, ls in (("T7", enough), ("T8", tight)):
        tot(row + ".n", "17", r"(\d+) orders of", ls)
        tot(row + ".s", "17", r"(\d+) states", ls)

    # Verification of the locks before the decision
    st("M1", "18", r"^   receipts, k=", count=3, n="sum")
    st("M2", "18", "carried, arbiters silent or forked", count=1, n="sum")
    st("M12", "18", "confirm, arbiters one chain", count=1, n="sum")
    st("M13", "18", "carried, arbiters one chain", count=1, n="sum")
    st("M14", "18", "has two branches that both answer", count=2)
    st("M15", "18", "a confirmation of the safe P1 forged", count=1)
    st("M16", "19", r"^   convict, m=2, R\d forks, handovers relayed",
       r"^   convict, k=\d, m=\d, R\d fork, handovers relayed", count=7)
    st("M17", "19", r"^   convict, m=2, .* corrupted late", count=2)
    for row, pattern in dict(
            M3="later arbiters check the confirmations",
            M4="the arbiters' word replaces",
            M5="a conflicting lock receipt counts",
            M6="the same, R1 unsafe, P1 safe",
            M7="confirm in the same situation",
            M8="a participant that sees the conflict gives up").items():
        st(row, "18", pattern, count=1)
    st("M9", "18", r"^   the same, k=2, m=1: ", count=1, n="sum")
    st("M10", "18", "checked by recorded, k=", count=3, n="sum")
    st("M11", "18", "checked by own proof, k=", count=3, n="sum")
    return t


def main():
    t = compute((HERE / "run.out").read_text())
    source = (HERE / "tables.in.tex").read_text()
    used = set(re.findall(r"<([A-Z]\d*\.\w+)>", source))
    if missing := used - set(t.value):
        sys.exit(f"no value for {sorted(missing)}")
    note = ("% Written by tables.py from tables.in.tex and run.out. "
            "Do not edit.\n")
    if len(sys.argv) > 1:
        Path(sys.argv[1]).write_text(note + re.sub(
            r"<([A-Z]\d*\.\w+)>", lambda m: f"{t.value[m[1]]:,}", source))
    for key in sorted(used, key=lambda k: (k[0], int("0" + re.sub(
            r"\D", "", k.split(".")[0])), k)):
        print(f"{key:12} {t.value[key]:>12,}   {t.source[key]}")


if __name__ == "__main__":
    main()
