"""A participant's policy as a monotone formula over authorities, evaluated.

Each leaf authority is, independently, in one of three states at the moment that matters:
  colluding (gives its secret or signature to the adversary early / signs anything),
  dead      (honest but does not answer),
  good      (answers when and only when its own evidence rule says so).
Secrecy (or unforgeability) of a policy is broken when the colluding leaves satisfy it.
Release (or liveness) fails when the good leaves do not satisfy it.
Read-once formulas over independent leaves, so both probabilities are exact by recursion.
Leaf probabilities for named parties are the chooser's own subjective numbers; for sampled
assemblies they are binomial tails from a pool with corrupt fraction phi and dead fraction o.
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tail import *

KEM = 1088 + 48          # one ML-KEM-768 encapsulation plus wrapped share (L13 table: n x (1,088+48) B)


class Leaf:
    def __init__(self, name, p_coll, p_dead, bytes_, cut):
        self.name, self.pc, self.pd, self.bytes, self.cut = name, p_coll, p_dead, bytes_, cut
    def sec(self):  # P[colluding leaves satisfy]
        return self.pc
    def dead(self):  # P[good leaves do not satisfy]
        return min(1.0, self.pc + self.pd)


def named(name, p_coll, p_dead):
    return Leaf(name, p_coll, p_dead, KEM, 1)


def sample(name, phi, o, c, t, keyed="per-seat"):
    """t-of-c over a random assembly. keyed='per-seat': one encapsulation per seat
    (construction A to the assembly). keyed='dealt': one dealt key held by the assembly."""
    pc = exp(ln_binom_ge(c, t, phi))
    # Secrecy is judged at the feared corrupt fraction phi; liveness at the fault rate
    # 'o' actually expected (seats that are corrupt-and-silent or honest-but-dead).
    pdead = exp(ln_binom_le(c, t - 1, 1 - o))
    L = Leaf(name, pc, 0.0, KEM * (c if keyed == "per-seat" else 1), t)
    L.dead = lambda: pdead
    return L


class Thresh:
    def __init__(self, name, t, kids):
        self.name, self.t, self.kids = name, t, kids
        self.bytes = sum(k.bytes for k in kids)
        self.cut = sum(sorted(k.cut for k in kids)[:t])
    def _atleast(self, ps, t):
        dp = [1.0] + [0.0] * len(ps)
        for p in ps:
            for j in range(len(ps), 0, -1):
                dp[j] = dp[j] * (1 - p) + dp[j - 1] * p
            dp[0] *= (1 - p)
        return sum(dp[t:])
    def sec(self):
        return self._atleast([k.sec() for k in self.kids], self.t)
    def dead(self):
        # fails if fewer than t kids are satisfied by good leaves
        ok = [1 - k.dead() for k in self.kids]
        return 1 - self._atleast(ok, self.t)


def AND(name, *kids):
    return Thresh(name, len(kids), list(kids))


def OR(name, *kids):
    return Thresh(name, 1, list(kids))


def l2(p):
    return "%7.1f" % log2(p) if p > 0 else "   -inf"


def show(node):
    print("  %-58s %s  %s  %8.1f kB  %5d" % (node.name, l2(node.sec()), l2(node.dead()), node.bytes / 1000, node.cut))


print("Policy                                                      log2 P[broken] log2 P[dead]  header   min cut")
print("-- one end: people the participant chose (probabilities are the chooser's own estimates)")
show(named("one notary (collusion 1%, dead 1%)", 0.01, 0.01))
fr = lambda: [named("f", 0.05, 0.05) for _ in range(5)]
show(Thresh("3 of 5 friends (each 5% / 5%)", 3, fr()))
show(Thresh("5 of 7 chosen notaries (each 2% / 2%)", 5, [named("n", 0.02, 0.02) for _ in range(7)]))
print("-- a standing group, 2/3 of 30 (members independent, 10% / 5%)")
show(Thresh("group of 30 at 21", 21, [named("g", 0.10, 0.05) for _ in range(30)]))
print("-- sampled assemblies from a pool (broken: at corrupt weight phi; dead: at an actual fault rate a)")
show(sample("assembly 26, all 26 (any-trust), phi=1/3, a=5%", 1/3, 0.05, 26, 26))
show(sample("assembly 56 at 51 (quorum 0.9), phi=1/3, a=3%", 1/3, 0.03, 56, 51))
show(sample("assembly 171 at 137 (quorum 0.8), phi=1/3, a=5%", 1/3, 0.05, 171, 137))
show(sample("assembly 171 at 137, phi=1/3, a=15%", 1/3, 0.15, 171, 137))
show(sample("holders 800 at 363, dealt key, phi=1/3, a=5%", 1/3, 0.05, 800, 363, keyed="dealt"))
show(sample("whole pool 1000 at 667, dealt key, phi=0.25, a=5%", 0.25, 0.05, 1000, 667, keyed="dealt"))
print("-- compositions")
show(AND("friends(3/5) AND assembly(171@137, phi=1/3)", Thresh("f", 3, fr()), sample("a", 1/3, 0.05, 171, 137)))
show(AND("two pools: assembly(56@51, phi=1/3) AND assembly(56@51, phi=1/2)",
         sample("a", 1/3, 0.03, 56, 51), sample("b", 0.5, 0.03, 56, 51)))
show(Thresh("2 of 3 pools, each assembly 91@78 (0.85); phi = 0.2, 1/3, 0.6", 2,
            [sample("a", 0.2, 0.03, 91, 78), sample("b", 1/3, 0.03, 91, 78), sample("c", 0.6, 0.03, 91, 78)]))
show(OR("recovery: friends(3/5) OR court (collusion 0.1%, dead 20%)", Thresh("f", 3, fr()), named("court", 0.001, 0.2)))
show(AND("high value: [friends(3/5) OR court] AND holders(800@363 dealt, phi=1/3)",
         OR("x", Thresh("f", 3, fr()), named("court", 0.001, 0.2)), sample("h", 1/3, 0.05, 800, 363, keyed="dealt")))
k = 28
mk = [named("m", 1/3, 0.0) for _ in range(k)]
A = Thresh("dealer-sampled keys: 26 of 28 makers' keys (maker corrupt w.p. 1/3; liveness by backup)", 26, mk)
A.dead = lambda: 0.0
show(A)
print()
print("Notes. 'min cut' is the smallest number of seats or named parties whose collusion breaks the policy.")
print("Header bytes: 1,136 B per key the sender encapsulates to. A sampled assembly keyed per seat costs")
print("c of them; an assembly holding one dealt key costs one.")
