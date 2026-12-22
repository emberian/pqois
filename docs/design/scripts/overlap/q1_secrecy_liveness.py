"""Q1: secrecy at n-1 / n-of-n and what restores liveness. python3 -I q1_secrecy_liveness.py
Model: holder seats are independent draws; phi = share that colludes to read early,
a = share that is silent at release for any reason. Nothing here is measured except
the constants quoted from leanSeal's page (marked LS) and Naraghi's paper (marked NA)."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from math import log2, inf, ceil, exp, log
from tails import lg_ge, lg_le, p_ge, p_le, min_cut, fmt, kl

print("== A. The trade for one threshold body (n holders, reconstruction r)")
print("   secrecy holds against p = r-1 colluders; release survives s = n-r silent; p + s = n-1.")
print("   smallest coalition that can either read early or block = min(r, n-r+1) <= ceil(n/2)  [NA Thm 4(c)]")
for n, r in [(4, 3), (7, 5), (26, 26), (100, 34), (100, 51), (100, 67), (100, 90), (100, 100)]:
    print(f"   n={n:4d} r={r:4d}: p={r-1:4d} s={n-r:4d}  min(read, block)={min(r, n-r+1)}")

print()
print("== B. The dial for a sampled holder body: fewest seats c (and r) with")
print("   P[Bin(c,phi) >= r] <= 2^-40 (secrecy) and P[fewer than r seats answer] <= 2^-L (release)")
print("   'any-trust' column: r = c, c = ceil(40/log2(1/phi)), P[all answer] = (1-a)^c")
hdr = "   phi    a    | any-trust c  P[live] | L=10: c  r  rho | L=20: c  r  rho"
print(hdr)
def best(phi, a, L, cmax=6000):
    for c in range(1, cmax):
        r = min_cut(c, phi, 40.0)
        if r is None:
            continue
        # release fails if silent > c - r
        if lg_ge(c, c - r + 1, a) <= -L:
            return c, r
    return None
for phi in (1/3, 0.5, 2/3, 0.8, 0.9):
    cat = ceil(40 / log2(1 / phi))
    for a in (0.01, 0.03, 0.05, 0.10):
        row = f"   {phi:.2f}  {a:.2f}  | {cat:5d}       {(1-a)**cat:6.3f}  |"
        for L in (10, 20):
            b = best(phi, a, L)
            row += (f" {b[0]:5d} {b[1]:5d} {b[1]/b[0]:.2f} |" if b else "   none          |")
        print(row)

print()
print("== C. Abort, identify, exclude, retry inside ONE fixed any-trust sample of k seats")
print("   (key generation, a shuffle of sealed cells: no private input, output is sealed or public-key only)")
print("   each failed attempt removes at least one seat that is corrupt or crashed; honest live seats never leave,")
print("   so secrecy (one honest seat) is unchanged. Attempts <= 1 + X, X ~ Bin(k, phi + (1-phi)a).")
print("   The adversary sees at most 1 + (corrupt seats) candidate outputs: bias = log2 of that, in bits.")
print("     k   phi    a   | E[attempts]  attempts at 2^-10  at 2^-40 | fresh resample: P[an attempt completes]")
for k, phi in ((26, 1/3), (40, 0.5), (69, 2/3)):
    for a in (0.03, 0.10):
        q = phi + (1 - phi) * a
        e = 1 + k * q
        def qt(L):
            for x in range(k + 1):
                if lg_ge(k, x + 1, q) <= -L:
                    return 1 + x
            return 1 + k
        fresh = ((1 - phi) * (1 - a)) ** k
        print(f"   {k:4d}  {phi:.2f}  {a:.2f} |   {e:6.1f}        {qt(10):4d}           {qt(40):4d}    |  2^{log2(fresh):.1f} if the corrupt always abort")

print()
print("== D. Hash-chain timed escrow (time restores release for crashed holders)")
LS_STEP_ATT = 3.5e-9     # LS: attacker's chained SHA-256 step
LS_STEP_M4 = 3.5e-9 * 6.6  # LS: one Apple M4 core is 6.6x slower (30 s lock -> 3 min 21 s)
NA_STEP_XEON = 70e-9     # NA: 2.1 GHz Xeon with SHA extensions
print(f"   LS: 30 s lock = {30/LS_STEP_ATT:.2e} steps; M4 core {LS_STEP_M4*1e9:.1f} ns/step; puzzle 452 B; 21 s to build on all M4 cores")
print("   gamma = adversary speed / honest solver speed. A pad that must stay closed for W seconds:")
print("   length W*nu_a steps; the maker spends gamma*W core-seconds building it (parallel across cores);")
print("   an honest solver opens it gamma*W seconds after it starts. Feasible iff gamma <= Theta/omega [NA Thm 2].")
print("     W (s)  gamma | steps       maker core-s   forced open after (s) | per k=28 makers, x2 cut-and-choose (core-s)")
for W in (2, 12, 30, 60, 600, 3600):
    for g in (2.0, 3.0, 6.6):
        steps = W / LS_STEP_ATT
        cs = g * W
        print(f"   {W:6d}   {g:4.1f} | {steps:9.2e}   {cs:9.0f}       {cs:9.0f}           | {28*2*cs:10.0f}")
print("   per-ciphertext sender puzzles (LS): 201 core-s and +512 B per sealed item at W = 30 s, gamma = 6.6")
print("   isogeny TLP (eprint 2026/2306 abstract): 1 h delay, 2.9 min serial generation on an M3; sqrt(T) generation")

print()
print("== E. Release policies compared. Seats from a pool with phi = 1/3 colluding; silent share a.")
print("   broken = can be read before the event; dead = does not open (or opens only via the slow path, as noted)")
phi = 1/3
def row(name, lb, ld, note=""):
    print(f"   {name:58s} {fmt(lb):>8s} {fmt(ld):>8s}  {note}")
print(f"   {'policy':58s} {'lg brk':>8s} {'lg dead':>8s}")
for a in (0.05, 0.15):
    print(f"   -- silent share a = {a}")
    # S0 any-trust 26 of 26
    lb0 = 26 * log2(phi); ld0 = log2(1 - (1 - a) ** 26)
    row("S0 any-trust 26 of 26", lb0, ld0)
    # quorum-dial holders
    for c, r in ((56, 51), (171, 137)):
        row(f"S1 holders {c} at {r}", lg_ge(c, r, phi), lg_ge(c, c - r + 1, a))
    # whole pool at 2f+1 (n = 1000): broken iff 667 collude
    row("S2 whole pool n=1000 at 667, dealt key", lg_ge(1000, 667, phi), lg_ge(1000, 334, a))
    # S3: 26 of 26 fast path OR [20 of the same 26 AND arbiter stall atom (171 at 137)]
    lb_fb = lg_ge(26, 20, phi) + lg_ge(171, 137, phi)
    lb3 = log2(2 ** lb0 + 2 ** lb_fb)
    # dead = [7 or more of the 26 silent] or [1..6 silent and the arbiter body below its quorum]
    def dead3(parb):
        p7 = p_ge(26, 7, a); p1 = 1 - (1 - a) ** 26
        return log2(p7 + (p1 - p7) * parb)
    row("S3 26of26 OR [20of26 AND arbiter(171@137) stall key]", lb3, dead3(p_ge(171, 35, a)), "slow path needs a standing arbiter")
    # S3b: 26 of 26 OR [20 of 26 AND whole-pool arbiter]
    lb_fb2 = lg_ge(26, 20, phi) + lg_ge(1000, 667, phi)
    row("S3b same, arbiter = whole pool n=1000 at 667", log2(2 ** lb0 + 2 ** lb_fb2), dead3(p_ge(1000, 334, a)))
    row("   (S3 fallback branch alone: 20of26 AND arbiter 171@137)", lb_fb, -inf)
    # S4: 26 of 26 OR sender opens itself (sender offline with prob 0.2)
    row("S4 26of26 OR sender self-open (sender offline 20%)", lb0, ld0 + log2(0.2), "sender holds an option")
    # S5: timed escrow at key posting; crash covered by time; dead only if a maker posted an inconsistent pad
    for m in (0.0, 0.01, 0.05):
        ld5 = log2(1 - (1 - m) ** 26) if m > 0 else -inf
        row(f"S5 26of26 + timed escrow; {m:.0%} of makers burn a bad pad", lb0, ld5, "opens after gamma*W; secrecy for W only")
    # S6: 26 of 28 makers + timed escrow, tolerates 2 bad pads
    for m in (0.01, 0.05):
        row(f"S6 26of28 + timed escrow; {m:.0%} burn", lg_ge(28, 26, phi), lg_ge(28, 3, m))
    # S7: D3 (26 of 28 makers, holders 800 at 363) -- min of the two
    lb7 = log2(2 ** lg_ge(28, 26, phi) + 2 ** lg_ge(800, 363, phi))
    row("S7 D3: 26of28 makers, seeds held 800 at 363", lb7, lg_ge(800, 438, a), "makers not needed at release")
    lb7b = log2(2 ** lg_ge(28, 26, 0.4) + 2 ** lg_ge(800, 363, 0.4))
    row("   (S7 at phi = 0.40)", lb7b, lg_ge(800, 438, a))
    row("   (S0/S5 at phi = 0.40)", 26 * log2(0.4), -inf)

print()
print("== F. Decaying threshold (timed secret sharing): r(t) = r0 - j after j timed extra shares open")
print("   n = 26 any-trust seats; j extra shares, one every T seconds; P[open by step j] at silent share a; secrecy at phi=1/3")
for a in (0.05, 0.15):
    line = f"   a={a:.2f}:"
    for j in (0, 1, 2, 3, 5, 8):
        line += f"  j={j}: live {p_le(26, j, a):.3f} / lg brk {lg_ge(26, 26 - j, phi):.1f}"
    print(line)

print()
print("== G. Gears for attestation or release bodies, all at 2^-40 against phi = 1/3 (GearBox control chain)")
gears = [(26, 26), (56, 51), (91, 78), (171, 137), (427, 321), (2566, 1797)]
print("   gear (c at q): P[stall] at a = 3%, 5%, 10%, 15%, 20%, 25%")
ps = {}
for c, q in gears:
    ps[(c, q)] = [p_ge(c, c - q + 1, a) for a in (0.03, 0.05, 0.10, 0.15, 0.20, 0.25)]
    print(f"   {c:5d} at {q:5d} (rho {q/c:.2f}; safe cut {2*q-c:4d}; lg unsafe {lg_ge(c, 2*q-c, 1/3):.1f}): " + "  ".join(f"{x:.3f}" for x in ps[(c, q)]))
print("   Markov gear policy: shift up after a stall, shift down after D = 20 clean slots. Stationary values:")
print("     a     | mean seats/slot  stalled-slot rate | fixed 171@137: stall rate | fixed 2566@1797: stall rate")
def stationary(pvec, D=20, iters=20000):
    G = len(pvec)
    # state (gear, clean count)
    st = {(0, 0): 1.0}
    for _ in range(iters):
        nx = {}
        for (g, k), w in st.items():
            p = pvec[g]
            # stall
            g2 = min(G - 1, g + 1)
            nx[(g2, 0)] = nx.get((g2, 0), 0.0) + w * p
            if k + 1 >= D and g > 0:
                nx[(g - 1, 0)] = nx.get((g - 1, 0), 0.0) + w * (1 - p)
            else:
                nx[(g, min(k + 1, D))] = nx.get((g, min(k + 1, D)), 0.0) + w * (1 - p)
        st = nx
    return st
for i, a in enumerate((0.03, 0.05, 0.10, 0.15, 0.20, 0.25)):
    pvec = [ps[g][i] for g in gears]
    st = stationary(pvec)
    seats = sum(w * gears[g][0] for (g, k), w in st.items())
    stall = sum(w * pvec[g] for (g, k), w in st.items())
    print(f"     {a:.2f}  |   {seats:8.0f}          {stall:.4f}       |        {ps[(171,137)][i]:.4f}          |      {ps[(2566,1797)][i]:.4f}")

print()
print("== H. Pruning silent members (accountable liveness by audit): slots until a silent member has missed d duties")
print("   duty rate c/n per slot; heartbeat = one 708 B ticket opening per member per epoch")
for n in (10**3, 10**4, 10**5, 10**6):
    c = 171
    print(f"   n={n:8d}: d=3 misses take {3*n/c:9.0f} slots; one heartbeat epoch of {n/c:7.0f} slots costs {n*708/1e6:8.1f} MB total, {708*c/n:8.2f} B per member per slot")

print()
print("== I. Holder bodies for a dealt key, by the pool's true colluding share (lg P[secrecy broken]) and silent share (lg P[dead])")
print("   body (c at r)      | phi=1/3   0.40   0.50   0.60 | a=5%    10%    15%    20% | share deliveries per key")
for c, r in ((26, 26), (63, 49), (111, 92), (171, 137), (232, 202), (800, 363)):
    br = [lg_ge(c, r, p) for p in (1/3, 0.4, 0.5, 0.6)]
    dd = [lg_ge(c, c - r + 1, a) for a in (0.05, 0.10, 0.15, 0.20)]
    print(f"   {c:4d} at {r:4d} ({r/c:.2f}) | " + " ".join(f"{x:6.1f}" for x in br) + " | " + " ".join(f"{x:6.1f}" for x in dd) + f" | {c}")

print()
print("== J. Holders as principals: 26-of-26 where each holder backs its own share up with its own t-of-m guardians")
print("   opening needs, for every i, holder i or its guardians' quorum. Guardians: 3 of 5, each colluding w.p. g, silent w.p. a")
from math import comb as _comb
def tail(n, k, p):
    return sum(_comb(n, j) * p**j * (1-p)**(n-j) for j in range(k, n + 1))
for g, a in ((0.05, 0.05), (0.10, 0.05), (0.10, 0.15)):
    gb = tail(5, 3, g)            # guardians collude
    gd = tail(5, 3, a)            # guardians dead (3 or more of 5 silent)
    for phi in (1/3, 0.5):
        brk = 26 * log2(phi + (1 - phi) * gb)
        dead = log2(1 - (1 - a * gd) ** 26)
        print(f"   guardian collusion {g:.2f}, silent {a:.2f}, phi={phi:.2f}: lg broken {brk:6.1f} (bare 26of26: {26*log2(phi):6.1f}); lg dead {dead:6.1f} (bare: {log2(1-(1-a)**26):5.1f}); 26 x 5 = 130 extra shares")
