"""Exact binomial / hypergeometric tails in log2. Standard library only. Run scripts with python3 -I.
Self-contained copy of the few functions needed from ../committees/tail.py (same model:
seats are independent draws from a pool with corrupt share phi)."""
from math import lgamma, log, log2, exp, inf, ceil, floor, sqrt

LN2 = log(2.0)


def _lse(ts):
    ts = [t for t in ts if t != -inf]
    if not ts:
        return -inf
    m = max(ts)
    return m + log(sum(exp(t - m) for t in ts))


def ln_c(n, k):
    if k < 0 or k > n:
        return -inf
    return lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)


def ln_pmf(c, k, p):
    if p <= 0.0:
        return 0.0 if k == 0 else -inf
    if p >= 1.0:
        return 0.0 if k == c else -inf
    return ln_c(c, k) + k * log(p) + (c - k) * log(1.0 - p)


def lg_ge(c, k, p):
    """log2 P[Bin(c,p) >= k]"""
    k = max(0, int(k))
    if k <= 0:
        return 0.0
    if k > c:
        return -inf
    return _lse(ln_pmf(c, j, p) for j in range(k, c + 1)) / LN2


def lg_le(c, k, p):
    """log2 P[Bin(c,p) <= k]"""
    k = int(k)
    if k >= c:
        return 0.0
    if k < 0:
        return -inf
    return _lse(ln_pmf(c, j, p) for j in range(0, k + 1)) / LN2


def p_ge(c, k, p):
    return 2.0 ** lg_ge(c, k, p)


def p_le(c, k, p):
    return 2.0 ** lg_le(c, k, p)


def kl(a, p):
    """D(a||p) in bits."""
    def t(x, y):
        return 0.0 if x == 0 else x * log2(x / y)
    return t(a, p) + t(1 - a, 1 - p)


def H(x):
    if x <= 0 or x >= 1:
        return 0.0
    return -x * log2(x) - (1 - x) * log2(1 - x)


def lg_c(n, k):
    return ln_c(n, k) / LN2


def min_cut(N, phi, lam=40.0):
    """smallest m with P[Bin(N,phi) >= m] <= 2^-lam (None if even m=N fails)."""
    lo, hi = 0, N + 1
    while lo < hi:
        mid = (lo + hi) // 2
        if lg_ge(N, mid, phi) <= -lam:
            hi = mid
        else:
            lo = mid + 1
    return lo if lo <= N else None


def fmt(x):
    if x == -inf:
        return "-inf"
    return f"{x:.1f}"
