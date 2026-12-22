"""Exact tails for committee sampling. Standard library only. Run scripts with python3 -I.

All probabilities are returned as log2 (floats), computed by log-sum-exp over exact
log-pmf terms (lgamma), so values down to 2^-5000 are meaningful.
"""
from math import lgamma, log, log2, exp, inf, ceil, floor

LN2 = log(2.0)


def _lse(terms):
    """log(sum(exp(t))) for an iterable of natural logs."""
    terms = [t for t in terms if t != -inf]
    if not terms:
        return -inf
    m = max(terms)
    return m + log(sum(exp(t - m) for t in terms))


def ln_binom_pmf(c, k, p):
    if p <= 0.0:
        return 0.0 if k == 0 else -inf
    if p >= 1.0:
        return 0.0 if k == c else -inf
    return (lgamma(c + 1) - lgamma(k + 1) - lgamma(c - k + 1)
            + k * log(p) + (c - k) * log(1.0 - p))


def ln_binom_ge(c, k, p):
    """ln P[Bin(c,p) >= k]. Sums pmf terms by recurrence from k upward (and stops when
    terms no longer matter); exact to double precision in the log."""
    if k <= 0:
        return 0.0
    if k > c:
        return -inf
    if p <= 0.0:
        return -inf
    if p >= 1.0:
        return 0.0
    if k <= c * p:  # tail is the bulk: use the complement
        lo = ln_binom_le(c, k - 1, p)
        return ln1mexp(lo)
    base = ln_binom_pmf(c, k, p)
    r = p / (1.0 - p)
    tot, term, j = 1.0, 1.0, k
    while j < c:
        term *= (c - j) / (j + 1.0) * r
        tot += term
        j += 1
        if term < tot * 1e-17:
            break
    return base + log(tot)


def ln_binom_le(c, k, p):
    """ln P[Bin(c,p) <= k]."""
    if k >= c:
        return 0.0
    if k < 0:
        return -inf
    if p <= 0.0:
        return 0.0
    if p >= 1.0:
        return -inf
    if k >= c * p:  # bulk: complement of the upper tail
        hi = ln_binom_ge(c, k + 1, p)
        return ln1mexp(hi)
    base = ln_binom_pmf(c, k, p)
    r = (1.0 - p) / p
    tot, term, j = 1.0, 1.0, k
    while j > 0:
        term *= j / (c - j + 1.0) * r
        tot += term
        j -= 1
        if term < tot * 1e-17:
            break
    return base + log(tot)


def ln_hyper_pmf(N, B, c, k):
    """Population N with B bad, draw c without replacement, k bad drawn."""
    if k < max(0, c - (N - B)) or k > min(B, c):
        return -inf
    def lc(a, b):
        return lgamma(a + 1) - lgamma(b + 1) - lgamma(a - b + 1)
    return lc(B, k) + lc(N - B, c - k) - lc(N, c)


def ln_hyper_ge(N, B, c, k):
    if k <= 0:
        return 0.0
    return _lse(ln_hyper_pmf(N, B, c, j) for j in range(k, min(B, c) + 1))


def ln_pois_pmf(lam, k):
    return k * log(lam) - lam - lgamma(k + 1)


def ln_pois_le(lam, k):
    return _lse(ln_pois_pmf(lam, j) for j in range(0, k + 1))


def ln_pois_ge(lam, k):
    hi = int(lam + 60 * (lam ** 0.5) + 200)
    return _lse(ln_pois_pmf(lam, j) for j in range(k, max(hi, k + 200)))


def b2(x):
    """natural log -> log2"""
    return x / LN2


def ln1mexp(a):
    """ln(1 - e^a) for a <= 0."""
    if a >= 0:
        return -inf
    if a > -1e-12:
        return log(-a)
    return log(1.0 - exp(a)) if a < -1e-3 else log(-(a + a * a / 2 + a ** 3 / 6))


def kl(a, p):
    """D(a || p) in nats, Bernoulli."""
    out = 0.0
    if a > 0:
        out += a * log(a / p)
    if a < 1:
        out += (1 - a) * log((1 - a) / (1 - p))
    return out


def min_c(pred, lo=1, hi=2000000):
    """Smallest c in [lo,hi] such that pred holds at c and at the next 3 values
    (tails are not monotone in c because thresholds round). Gallop, bisect, then
    walk down while the property keeps holding."""
    def ok(c):
        return pred(c) and pred(c + 1) and pred(c + 2) and pred(c + 3)
    if ok(lo):
        return lo
    a, b = lo, max(lo * 2, lo + 8)
    while not ok(b):
        a, b = b, b * 2
        if a > hi:
            return None
    while b - a > 1:
        m = (a + b) // 2
        if ok(m):
            b = m
        else:
            a = m
    # rounding can leave isolated earlier solutions; look a little below
    c = b
    for d in range(1, 40):
        if c - d >= lo and ok(c - d):
            c = c - d
        elif d > 12:
            break
    return c


def bad_count(c, tau):
    """Smallest number of corrupt seats that breaks a committee whose tolerance is
    'strictly fewer than tau*c corrupt'."""
    return int(ceil(tau * c - 1e-9))


def ln_p_threshold(c, tau, phi, N=None):
    """ln P[corrupt seats >= tau*c]; binomial unless a finite population N is given."""
    k = bad_count(c, tau)
    if N is None:
        return ln_binom_ge(c, k, phi)
    return ln_hyper_ge(N, int(round(phi * N)), c, k)
