"""Reproduce published committee numbers as a check on tail.py."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tail import *

print("== Algorand (eprint 2017/454 App. B.2): h=0.8, tau_step=2000, T=0.685; claims both conditions fail w.p. <= 5e-9")
tau, h, T = 2000, 0.8, 0.685
thr = T * tau
# (1) g > T*tau ; violated when g <= T*tau, g ~ Pois(h*tau)
a = ln_pois_le(h * tau, int(floor(thr)))
# (2) g/2 + b <= T*tau ; violated when K + 2L > 2*T*tau, K~Pois(h tau), L~Pois((1-h)tau)
terms = []
for L in range(0, 1200):
    kmin = int(floor(2 * thr - 2 * L)) + 1
    terms.append(ln_pois_pmf((1 - h) * tau, L) + (ln_pois_ge(h * tau, max(kmin, 0)) if kmin > 0 else 0.0))
b = _lse = None
from tail import _lse
b = _lse(terms)
print("  P[cond1 fails] = 2^%.1f = %.2e ; P[cond2 fails] = 2^%.1f = %.2e" % (b2(a), exp(a), b2(b), exp(b)))

print("== OmniLedger (2017/406 Fig.5 / fn.1): binomial, P=0.25, N=100, X>=34 ; shard 600 at 25%% for 1e-6")
print("  Elastico-size 100 @25%%: P[X>=34] = %.4f" % exp(ln_binom_ge(100, 34, 0.25)))
p = exp(ln_binom_ge(100, 34, 0.25))
print("  16 shards x 6 epochs all good: %.3f -> failure %.3f (paper: 97%%)" % ((1 - p) ** 96, 1 - (1 - p) ** 96))
print("  600 @25%%: P[X>=200] = %.2e" % exp(ln_binom_ge(600, 200, 0.25)))

print("== RapidChain (2018/460): n=4000, t<n/3, m=250, committee tolerance 1/2; epoch failure < 6e-7 (16 committees)")
for N, m in ((4000, 250), (2000, 200), (1000, 175)):
    B = N // 3
    lp = ln_hyper_ge(N, B, m, m // 2)  # corrupt >= half
    print("  n=%d m=%d: P[one committee >= 1/2 corrupt] = %.2e ; x(n/m)=%.2e" % (N, m, exp(lp), exp(lp) * N / m))

print("== GearBox (2021/211 abstract, sec 1.1): n=10000, 30%% corrupt, 2^-60")
N, B = 10000, 3000
def need(S, N=N, B=B, lam=60):
    # committee must have corruption at most S (i.e. fails if corrupt > S*c)
    return min_c(lambda c: b2(ln_hyper_ge(N, B, c, int(floor(S * c)) + 1)) <= -lam, lo=5, hi=10000)
for S, claim in ((0.99, 35), (0.39, 1713), (1/3, 5886)):
    print("  S=%.4f: min committee %s (paper %d)" % (S, need(S), claim))
c = min_c(lambda c: b2(ln_binom_ge(c, int(floor(c / 3)) + 1, 0.30)) <= -60, lo=100, hi=40000)
print("  n=inf, <=1/3 from 30%%: %s (paper 16037)" % c)

print("== negatives-revisited sec 4 / limits sec 4: any-trust 26 @1/3 -> 2^-41; 69 @2/3 -> 2^-40; honest-majority 845 @0.45")
print("  (1/3)^26 = 2^%.1f ; (2/3)^69 = 2^%.1f" % (26 * log2(1/3), 69 * log2(2/3)))
c = min_c(lambda c: b2(ln_binom_ge(c, bad_count(c, 0.45), 1/3)) <= -40, lo=10)
print("  corrupt < 0.45c from phi=1/3 at 2^-40: c = %s (NR: 845)" % c)
for phi, claim in ((0.10, 120), (0.20, 504), (0.25, 1426)):
    c = min_c(lambda c: b2(ln_binom_ge(c, bad_count(c, 1/3), phi)) <= -40, lo=10)
    print("  corrupt < c/3 from phi=%.2f at 2^-40: c = %s (limits.md: %d)" % (phi, c, claim))
