"""Amplification across layers of randomly drawn committees: exact tails.

Model. A pool with corrupt weight fraction phi. A seat is an independent draw from
the pool (binomial; weighted sortition gives this, and it upper-bounds sampling
without replacement). A committee of c seats with tolerance tau is BAD when at least
tau*c seats are corrupt. Static corruption unless a section says otherwise.
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tail import *
from tail import _lse


def L2(x):
    return "%7.1f" % b2(x) if x != -inf else "   -inf"


def ln_m_of_K(K, m, lnp):
    """ln P[at least m of K independent committees are bad], each bad w.p. e^lnp."""
    if m <= 0:
        return 0.0
    terms = []
    ln1p = ln1mexp(lnp) if lnp < 0 else -inf
    for j in range(m, K + 1):
        t = lgamma(K + 1) - lgamma(j + 1) - lgamma(K - j + 1) + j * lnp
        if K - j > 0:
            t += (K - j) * ln1p
        terms.append(t)
    return _lse(terms)


# ---------------------------------------------------------------- A
print("=" * 78)
print("A. One committee: seats needed, by job (binomial sampling)")
print("   any-trust: fails only if every seat is corrupt")
print("   quorum rho: safe iff corrupt < (2rho-1)c ; live iff corrupt+offline <= (1-rho)c")
print()
print("A1. any-trust size for 2^-lambda")
print("  phi    lam=20  lam=40  lam=60  lam=80")
for phi in (0.10, 0.20, 0.25, 1/3, 0.5, 2/3, 0.8, 0.9):
    print("  %.3f " % phi + "".join("%8d" % ceil(lam / -log2(phi)) for lam in (20, 40, 60, 80)))
print()
print("A2. threshold committee: smallest c with P[corrupt >= tau*c] <= 2^-lambda")
for lam in (20, 40, 60):
    print("  lambda = %d" % lam)
    print("    phi    tau=1/3  tau=0.40  tau=0.45  tau=1/2  tau=0.60  tau=0.80")
    for phi in (0.10, 0.20, 0.25, 0.30, 1/3):
        row = "    %.3f" % phi
        for tau in (1/3, 0.40, 0.45, 0.5, 0.6, 0.8):
            if tau <= phi + 1e-9:
                row += "%9s" % "none"
                continue
            c = min_c(lambda c: b2(ln_p_threshold(c, tau, phi)) <= -lam, lo=4, hi=4000000)
            row += "%9s" % c
        print(row)
print()
print("A3. Chernoff exponent per seat, D(tau||phi) in bits, and seats per 40 bits")
print("    phi    tau=1/3          tau=1/2          tau=0.8          any-trust")
for phi in (0.10, 0.20, 0.25, 0.30):
    row = "    %.2f " % phi
    for tau in (1/3, 0.5, 0.8, 1.0):
        d = kl(tau, phi) / LN2
        row += " %6.4f (%5d) " % (d, ceil(40 / d))
    print(row)

# ---------------------------------------------------------------- B
print()
print("=" * 78)
print("B. Combining K committees at EQUAL TOTAL SEATS N = K*c  (tau = 1/3)")
print("   Each cell: log2 P[unsafe] / log2 P[not live]. A committee is bad (can equivocate)")
print("   and also not live when at least c/3 of its seats are corrupt (corrupt seats silent,")
print("   nobody else offline). 'flat' = one committee of N seats = counting every seat of")
print("   the K committees against N/3 (union count). 'AND' = unsafe only if all K are bad,")
print("   so every committee must sign and one dead committee stalls. 'm-of-K' = unsafe if")
print("   at least m are bad, stalls if more than K-m are dead.")
for phi in (0.20, 0.25):
    print("  phi = %.2f" % phi)
    print("      N     K     c   p_c(log2)       flat             AND            2/3-of-K          maj-of-K")
    for N in (600, 1200, 2400):
        flat = ln_p_threshold(N, 1/3, phi)
        for K in (3, 4, 8, 12, 24):
            c = N // K
            lnp = ln_p_threshold(c, 1/3, phi)
            def cell(m):
                return "%s/%s" % (L2(ln_m_of_K(K, m, lnp)).strip().rjust(7), L2(ln_m_of_K(K, K - m + 1, lnp)).strip().ljust(6))
            m23 = int(ceil(2 * K / 3 - 1e-9))
            print("   %5d  %4d  %4d   %s   %s/%s  %s  %s  %s" % (
                N, K, c, L2(lnp), L2(flat).strip().rjust(7), L2(flat).strip().ljust(6), cell(K), cell(m23), cell(K // 2 + 1)))

# ---------------------------------------------------------------- C
print()
print("=" * 78)
print("C. Minimum cut: seats the adversary must hold to break the structure, and the")
print("   exponent it buys.  ln(1/p) ~ cut * D(tau||phi)/tau for every structure.")
print("   (phi = 0.25, tau = 1/3, N = 1200 seats)")
phi, tau, N = 0.25, 1/3, 1200
dpt = kl(tau, phi) / LN2 / tau
print("   bits per cut seat predicted by D/tau: %.4f" % dpt)
print("   structure                 cut(seats)  cut/N    log2 p    bits per cut seat")
rows = [("flat 1200", 1, 1)]
for K, m, name in ((4, 4, "AND 4x300"), (12, 12, "AND 12x100"), (12, 8, "2/3 of 12x100"), (12, 7, "maj of 12x100"),
                   (24, 13, "maj of 24x50")):
    rows.append((name, K, m))
for name, K, m in rows:
    c = N // K
    lnp = ln_p_threshold(c, tau, phi)
    lnP = ln_m_of_K(K, m, lnp)
    cut = m * bad_count(c, tau)
    print("   %-24s %8d   %5.3f  %s   %8.4f" % (name, cut, cut / N, L2(lnP), -b2(lnP) / cut))

# ---------------------------------------------------------------- D
print()
print("=" * 78)
print("D. Recursion: majority-of-k at every level over leaf committees (tau = 1/3 at leaves)")
print("   seats = c*k^d ; worst-case (adversary places corruptions after seeing the tree)")
print("   needs fraction tau*(m/k)^d of seats ; random static assignment gives log2 p below.")
print("   flat = one committee with the same number of seats.")
for phi in (0.20, 0.25):
    print("  phi = %.2f" % phi)
    print("     c    k   d    seats   worst-case-frac   log2 p(tree)   log2 p(flat)   tree/flat exponent")
    for c in (30, 100):
        for k in (3, 5):
            m = k // 2 + 1
            for d in (0, 1, 2, 3):
                lnp = ln_p_threshold(c, 1/3, phi)
                for _ in range(d):
                    lnp = ln_m_of_K(k, m, lnp)
                seats = c * k ** d
                flat = ln_p_threshold(seats, 1/3, phi)
                wc = (1/3) * (m / k) ** d
                print("   %4d  %2d  %2d  %7d      %6.4f        %s        %s        %5.3f" % (
                    c, k, d, seats, wc, L2(lnp), L2(flat), lnp / flat))

# ---------------------------------------------------------------- E
print()
print("=" * 78)
print("E. Gap amplification: fraction of BAD committees ('virtual corrupt fraction')")
print("   after one level of small committees.  log2 p_c.")
print("   tau   phi     c=10    c=20    c=30    c=50   c=100   c=200")
for tau in (1/3, 0.5):
    for phi in (0.10, 0.20, 0.25, 0.30):
        row = "   %.2f  %.2f " % (tau, phi)
        for c in (10, 20, 30, 50, 100, 200):
            row += " %s" % L2(ln_p_threshold(c, tau, phi))
        print(row)

# ---------------------------------------------------------------- F
print()
print("=" * 78)
print("F. Equal COMMUNICATION, when the protocol inside a committee costs c^2 messages")
print("   and the top level costs K^2 messages between committees, each carried by a")
print("   certificate checked by c' receivers (K^2 * c). Budget M messages.")
print("   flat: c = sqrt(M).  two-level: K committees of c, majority of K, cost K*c^2 + K^2*c.")
for phi in (0.20, 0.25):
    print("  phi = %.2f, tau = 1/3" % phi)
    print("        M      flat c  log2 p(flat) |  best two-level: K     c   seats   log2 p   | AND-in-time: K slots of c=sqrt(M/K)")
    for M in (10**4, 10**5, 10**6, 10**7):
        cf = int(M ** 0.5)
        flat = ln_p_threshold(cf, 1/3, phi)
        best = None
        for K in range(3, 400, 2):
            # largest c with K*c^2 + K^2*c <= M
            c = int((-K * K + (K ** 4 + 4 * K * M) ** 0.5) / (2 * K))
            if c < 4:
                continue
            lnp = ln_p_threshold(c, 1/3, phi)
            lnP = ln_m_of_K(K, K // 2 + 1, lnp)
            if best is None or lnP < best[0]:
                best = (lnP, K, c)
        bestT = None
        for K in range(1, 65):
            c = int((M / K) ** 0.5)
            lnP = K * ln_p_threshold(c, 1/3, phi)
            if bestT is None or lnP < bestT[0]:
                bestT = (lnP, K, c)
        print("   %9d  %6d   %s    |   %4d  %4d  %6d  %s   |  K=%d c=%d log2 p=%s" % (
            M, cf, L2(flat), best[1], best[2], best[1] * best[2], L2(best[0]), bestT[1], bestT[2], L2(bestT[0])))

# ---------------------------------------------------------------- G
print()
print("=" * 78)
print("G. Graceful degradation: log2 P[broken] against the true corrupt fraction")
print("   (structures sized near 2^-40 at phi = 0.25 where they have a design point)")
structs = [
    ("flat 1440, tau 1/3", lambda phi: ln_p_threshold(1440, 1/3, phi)),
    ("AND 4 x 360, tau 1/3", lambda phi: 4 * ln_p_threshold(360, 1/3, phi)),
    ("maj of 7 x 420 (2940)", lambda phi: ln_m_of_K(7, 4, ln_p_threshold(420, 1/3, phi))),
    ("flat 190, tau 1/2", lambda phi: ln_p_threshold(190, 0.5, phi)),
    ("flat 60, tau 0.8", lambda phi: ln_p_threshold(60, 0.8, phi)),
    ("any-trust 26", lambda phi: 26 * log(phi)),
    ("any-trust 69", lambda phi: 69 * log(phi)),
    ("AND 3 x any-trust 9", lambda phi: 27 * log(phi)),
]
phis = (0.10, 0.20, 0.25, 0.30, 0.35, 0.40, 0.50, 0.60, 0.67)
print("   %-24s" % "structure" + "".join("  %5.2f" % p for p in phis))
for name, f in structs:
    print("   %-24s" % name + "".join(" %6.0f" % b2(f(p)) for p in phis))

# ---------------------------------------------------------------- H
print()
print("=" * 78)
print("H. Confirmation depth: one committee of c seats per slot, drawn independently of")
print("   the branch; a decision is reversed only if K consecutive committees are bad.")
print("   log2 p^K. Compare 'flat' = one committee of K*c seats.")
for tau, label in ((1/3, "tau = 1/3 (quorum 2/3, partial synchrony)"), (0.6, "tau = 0.6 (quorum 0.8; live only if faults+offline <= 20%)")):
    print("  " + label)
    for phi in (0.20, 0.25, 0.30):
        print("   phi=%.2f     c:" % phi + "".join("%9d" % c for c in (50, 100, 150, 300, 600)))
        for K in (1, 2, 3, 4, 6, 8):
            row = "      K=%d       " % K
            for c in (50, 100, 150, 300, 600):
                row += "  %s" % L2(K * ln_p_threshold(c, tau, phi))
            print(row)
        row = "      flat 4c   "
        for c in (50, 100, 150, 300, 600):
            row += "  %s" % L2(ln_p_threshold(4 * c, tau, phi))
        print(row)

# ---------------------------------------------------------------- I
print()
print("=" * 78)
print("I. Quorum dial (safety-liveness dichotomy, 2L + S < 1 under partial synchrony).")
print("   Quorum fraction rho. Safe iff corrupt < (2rho-1)c. Live iff corrupt+offline <= (1-rho)c.")
print("   Seats for safety 2^-40 against a pool that is phi_s corrupt, then the probability")
print("   that such a committee is live when the true faulty fraction (corrupt or offline) is a.")
for phi_s in (1/3, 0.40, 0.50):
    print("  safety designed for phi_s = %.2f" % phi_s)
    print("    rho    S=2rho-1  L=1-rho   seats |  P[live] at a = 0.01    0.03    0.05    0.10    0.20    0.30")
    for rho in (1.0, 0.95, 0.90, 0.85, 0.80, 0.75, 0.70, 2/3 + 1e-9):
        S = 2 * rho - 1
        if S <= phi_s + 1e-6:
            print("    %.3f  %.3f     %.3f    none" % (rho, S, 1 - rho))
            continue
        if rho >= 1.0:
            c = int(ceil(40 / -log2(phi_s)))
        else:
            c = min_c(lambda c: b2(ln_p_threshold(c, S, phi_s)) <= -40, lo=4, hi=4000000)
        if c is None:
            print("    %.3f  %.3f     %.3f    >60000" % (rho, S, 1 - rho))
            continue
        row = "    %.3f  %.3f     %.3f  %6d |          " % (rho, S, 1 - rho, c)
        for a in (0.01, 0.03, 0.05, 0.10, 0.20, 0.30):
            kmax = int(floor((1 - rho) * c + 1e-9))
            row += "  %6.4f" % exp(ln_binom_le(c, kmax, a))
        print(row)

# ---------------------------------------------------------------- I2
print()
print("=" * 78)
print("I2. Worst case instead of random: every party sits on d committees of c seats and")
print("    the adversary picks whom to corrupt AFTER seeing the assignment. Counting bound:")
print("    a committee is bad only with >= tau1*c corrupt seats, so with a fraction phi of")
print("    parties corrupt at most phi/tau1 of the committees are bad. A top layer that")
print("    tolerates a fraction tau2 of bad committees therefore holds iff phi < tau1*tau2.")
print("    tau1   tau2   phi_max    (three layers: times tau3 again)")
for t1, t2 in ((1/3, 1/3), (1/3, 0.5), (0.5, 0.5), (0.6, 0.5), (0.8, 0.5), (0.8, 1/3)):
    print("    %.3f  %.3f  %.3f      %.3f (tau3 = 1/2)" % (t1, t2, t1 * t2, t1 * t2 * 0.5))
print("    Check against Ethereum's committee floor (attacker with 1/3 gets 2/3 of a committee):")
for c in (109, 111, 128):
    print("      c = %d: log2 P[Bin(c,1/3) >= 2c/3] = %.1f" % (c, b2(ln_binom_ge(c, int(ceil(2 * c / 3 - 1e-9)), 1/3))))

# ---------------------------------------------------------------- J
print()
print("=" * 78)
print("J. Newcomer quota. A committee reserves a fraction w of its seats for a newcomer")
print("   stratum that is assumed ENTIRELY corrupt; the rest are drawn from veterans with")
print("   corrupt fraction phi_v. Bad iff corrupt >= tau*c. Seats for 2^-40.")
print("   'mixed' = no strata: newcomers hold weight share w of one pool (phi = phi_v(1-w)+w).")
for tau in (1/3, 0.5):
    print("  tau = %.3f" % tau)
    print("    phi_v    w:      0      0.02     0.05     0.10     0.15     0.20")
    for phi_v in (0.10, 0.20, 0.25):
        for mode in ("quota", "mixed"):
            row = "    %.2f %-6s" % (phi_v, mode)
            for w in (0.0, 0.02, 0.05, 0.10, 0.15, 0.20):
                def pred(c, w=w):
                    if mode == "quota":
                        nq = int(round(w * c))
                        need = bad_count(c, tau) - nq
                        return b2(ln_binom_ge(c - nq, need, phi_v)) <= -40
                    return b2(ln_p_threshold(c, tau, phi_v * (1 - w) + w)) <= -40
                eff = phi_v * (1 - w) + w
                if eff >= tau - 1e-9:
                    row += "%9s" % "none"
                    continue
                row += "%9s" % min_c(pred, lo=10, hi=4000000)
            print(row)

# ---------------------------------------------------------------- K
print()
print("=" * 78)
print("K. Redundant assemblies with cross-check. R committees of c seats do the same")
print("   deterministic task. A wrong result is accepted only if EVERY assembly returns it.")
print("   (a) opaque outputs (each assembly speaks with one voice at threshold tau = 1/2):")
print("       P[all R bad].   (b) attributable members, any single honest member can")
print("       raise a checkable objection: P[every seat corrupt] = phi^(R*c).")
print("   phi     R   c    seats   (a) log2    (b) log2")
for phi in (0.25, 1/3, 0.5):
    for R, c in ((1, 60), (3, 20), (6, 10), (2, 13), (3, 23)):
        a = R * ln_p_threshold(c, 0.5, phi)
        b = R * c * log(phi)
        print("   %.2f  %3d %4d  %5d    %s     %s" % (phi, R, c, R * c, L2(a), L2(b)))

# ---------------------------------------------------------------- L
print()
print("=" * 78)
print("L. Escalation ladder for a checkable claim. Level i has c_i seats; any seated")
print("   honest member can object; an objection moves the claim one level up; the top")
print("   level is a threshold committee (tau = 1/3) or the whole pool.")
print("   A false claim stands only if no honest seat objects at level 0.")
print("   Expected seats used when a fraction g of claims draw a (true or frivolous) objection.")
ladders = {"26 -> 300 -> 1500": (26, 300, 1500), "40 -> 400 -> 4000": (40, 400, 4000), "69 -> 600 -> 2600": (69, 600, 2600)}
for name, lad in ladders.items():
    print("   ladder %s" % name)
    for phi in (0.25, 1/3, 0.5):
        p0 = lad[0] * log(phi)
        row = "     phi=%.2f  P[false claim unchallenged] = 2^%.0f ;" % (phi, b2(p0))
        if phi < 1/3 - 1e-9:
            row += " top level bad 2^%.0f ;" % b2(ln_p_threshold(lad[-1], 1/3, phi))
        else:
            row += " top level needs the whole pool ;"
        exps = []
        for g in (0.0, 0.01, 0.1):
            e = lad[0] + g * lad[1] + g * g * lad[2]
            exps.append("%.0f" % e)
        row += " mean seats at g=0, 0.01, 0.1: " + ", ".join(exps)
        print(row)
