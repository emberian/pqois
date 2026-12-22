#!/usr/bin/env python3
"""Arithmetic behind docs/design/timed-release.md. Inputs are figures read from
the sources named in each section; everything printed is derived from them."""
from math import sqrt

def dur(s):
    if s < 120: return f"{s:.3g} s"
    if s < 7200: return f"{s/60:.3g} min"
    if s < 172800: return f"{s/3600:.3g} h"
    return f"{s/86400:.3g} d"

print("== A. Chained SHA-256 (leanSeal paper, Tables 4 and 5, sections 4.3, 5.2)")
CPU_CORE = 23.2e-9      # s per chained hash, one M4 core (measured)
CPU_RATE = 461e6        # hashes/s, M4 Air, all 10 cores (measured)
GPU_RATE = 2.96e9       # hashes/s, M4 Max GPU (measured, batch)
BUILD_MEASURED = 0.70   # laptop-seconds per delay-second at 3.5 ns (measured)
ATT = {"model low 9.7 ns": 9.7e-9, "published core 13.0 ns": 13.0e-9,
       "assumed 3.5 ns": 3.5e-9, "A=10, 1.3 ns": 1.3e-9}
for name, l in ATT.items():
    print(f"  attacker {name:24s} advantage over one M4 core = {CPU_CORE/l:5.2f}"
          f"   build s per delay-s: CPU {1/(l*CPU_RATE):5.2f}, GPU {1/(l*GPU_RATE):5.3f}"
          f"   product P*l: CPU {l*CPU_RATE:5.2f}, GPU {l*GPU_RATE:5.2f}")
print("  measured build at 3.5 ns is 0.70 (not 0.62): use measured ratio below")
PROVE = 338e3           # SHA-256 compressions proved per s, Flock, multithreaded
print("\n  W          hashes N    build CPU   build GPU   open, 1 core   late by     Wh@20W   if A=10: hidden for   proof of form")
for W in (2, 12, 30, 60, 600, 3600, 86400, 30*86400):
    N = W / 3.5e-9
    b_cpu = BUILD_MEASURED * W
    b_gpu = N / GPU_RATE
    op = N * CPU_CORE
    print(f"  {dur(W):9s} {N:10.3g}  {dur(b_cpu):10s}  {dur(b_gpu):10s}  {dur(op):12s}  {dur(op-W):10s} "
          f"{b_cpu*20/3600:8.3g}   {dur(N*1.3e-9):12s}        {dur(N/PROVE)}")

print("\n== B. Isogeny puzzle (eprint 2026/2306, Table 2, serial, Apple M3, SageMath)")
tab = {60: (24.3, 36.8), 600: (78.3, 114.4), 1800: (126, 187.9), 3600: (174, 302.3),
       7200: (246, 416.7), 43200: (582, 976.3), 86400: (822, 1403), 604800: (2166, 3656)}
for T, (g, kb) in tab.items():
    print(f"  target {dur(T):8s} gen {dur(g):9s} size {kb:7.1f} KB   gen/sqrt(T/1h) = {g/sqrt(T/3600):6.1f} s")
print("  If the fastest solver is F times faster than SageMath on an M3, real secrecy of H needs target F*H:")
for H in (3600, 86400):
    for F in (1, 10, 100, 1000):
        g = 174 * sqrt(F * H / 3600); kb = 302.3 * sqrt(F * H / 3600)
        print(f"    hidden {dur(H):6s} F={F:5d}: gen ~{dur(g):9s} size ~{kb/1024:6.2f} MB; "
              f"SageMath/M3 solver needs {dur(F*H)}")

print("\n== C. Repeated squaring, LCS35 (Rivest's slides; CSAIL news)")
t = 79685186856218
cpu = 3.25 * 365.25 * 86400; fpga = 61 * 86400
print(f"  squarings {t:.4g}; CPU {cpu/t*1e9:.0f} ns each (3 y 3 mo); FPGA {fpga/t*1e9:.0f} ns each (2 months); "
      f"ratio {cpu/fpga:.0f}")
for asic in (1, 3, 5):
    print(f"  projected ASIC {asic} ns per squaring: {cpu/t*1e9/asic:.0f} times the CPU")

print("\n== D. Class-group squaring (Chia docs and a timelord log)")
print(f"  ASIC 1,000,000 ips vs fastest CPU 260,000: {1e6/260e3:.1f}; vs 193,000 (i9): {1e6/193e3:.1f}; "
      f"vs 135,000 (Ryzen 2600X): {1e6/135e3:.1f}; vs the ASIC's host CPU 58,427: {1016771/58427:.1f}")

print("\n== E. Memory latency (PoSME paper and IETF draft; Abadi et al.)")
print(f"  DDR5 40-50 ns vs on-die SRAM 1-5 ns: {40/5:.0f} to {50/1:.0f} (draft says 10-45)")
print("  Abadi et al. 2005, Table III: CPU-bound 17.5 across five machines, memory-bound 4.5")

print("\n== F. Parallel work as a clock: Bitcoin network vs one laptop (leanSeal 4.3, Table 5)")
print(f"  1e21 hashes/s over 461e6 = {1e21/461e6:.2g} laptops")
