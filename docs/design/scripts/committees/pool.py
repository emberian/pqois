"""Joining and leaving a sampling pool: how fast, and what a flood of newcomers can do."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tail import *

print("1. Promotion cap. Vested weight may grow by at most a fraction r per epoch. Worst case:")
print("   every promoted unit is the adversary's. Epochs until the adversary's share of vested")
print("   weight reaches x, starting from share x0:  t = ln((1-x0)/(1-x)) / ln(1+r).")
print("   r/epoch   x0=0 -> 0.20   0 -> 1/3   0.10 -> 1/3   0.20 -> 1/3   0 -> 1/2")
for r in (0.001, 0.005, 0.01, 0.02, 0.05):
    f = lambda x0, x: log((1 - x0) / (1 - x)) / log(1 + r)
    print("   %.3f     %8.0f    %8.0f    %8.0f      %8.0f     %8.0f" % (r, f(0, .2), f(0, 1/3), f(.1, 1/3), f(.2, 1/3), f(0, .5)))

print()
print("2. Cost of holding a share x of vested weight when weight is earned by service.")
print("   Honest vested weight H units. Each unit costs its operator o per epoch to keep and")
print("   took T epochs of probation service to vest. Adversary needs A = H*x/(1-x) units.")
print("   Sunk cost to get there = A*T*o ; running cost = A*o per epoch. In units of H*o:")
print("   x       A/H     sunk (T=30)  sunk (T=180)  per-epoch")
for x in (0.10, 0.20, 0.25, 1/3, 0.5):
    A = x / (1 - x)
    print("   %.3f  %6.3f   %8.1f     %8.1f     %6.3f" % (x, A, A * 30, A * 180, A))

print()
print("3. A newcomer stratum with a seat quota w: each slot seats c members, of which w*c come")
print("   from the N_new identities in probation. Expected duties per newcomer per day")
print("   (86,400 slots) and days to complete S = 50 verified duties.")
print("   c     w     N_new     duties/day    days to 50 duties")
for c, w in ((171, 0.05), (171, 0.10), (600, 0.05)):
    for Nn in (100, 10_000, 1_000_000):
        d = 86400 * w * c / Nn
        print("   %4d  %.2f  %9d  %10.2f    %10.1f" % (c, w, Nn, d, 50 / d))

print()
print("4. Flooding the probation stratum. With a quota, a flood of Sybil newcomers changes no")
print("   committee's composition beyond w; it only dilutes honest newcomers' duties. With a")
print("   single mixed pool the flood raises the corrupt fraction directly.")
print("   Committee c=171, quorum 0.8 (equivocation needs 103 corrupt seats), veterans 20% corrupt.")
print("   newcomers/veterans   mixed pool: phi_eff, log2 P[bad]    quota w=0.10: log2 P[bad]")
c, need, phiv = 171, 103, 0.20
nq = int(round(0.10 * c))
q = b2(ln_binom_ge(c - nq, need - nq, phiv))
for ratio in (0.0, 0.1, 0.5, 1.0, 3.0, 10.0):
    phie = (phiv + ratio) / (1 + ratio)
    print("   %5.1f                 %.3f    %8.1f                      %8.1f" % (ratio, phie, b2(ln_binom_ge(c, need, phie)), q))

print()
print("5. Leaving without notice. Quorum rho of c seats; a seat is silent with probability a")
print("   (left, offline or corrupt). P[assembly reaches quorum].")
print("   c     rho     a=0.02   0.05    0.10    0.15    0.20    0.25")
for c, rho in ((56, 0.9), (91, 0.85), (171, 0.8), (427, 0.75), (2566, 0.70)):
    row = "   %4d  %.2f  " % (c, rho)
    for a in (0.02, 0.05, 0.10, 0.15, 0.20, 0.25):
        row += "  %6.4f" % exp(ln_binom_le(c, int(floor((1 - rho) * c + 1e-9)), a))
    print(row)
