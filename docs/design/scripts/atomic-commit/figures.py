"""The arithmetic behind the figures that the paper gives in its text.

Usage: python3 -I figures.py > figures.out
"""

SIGNATURE = 3309        # bytes, ML-DSA-65, FIPS 204

print("Two certificates at threshold k of n validators share at least 2k - n signers")
for n, k, f in ((31, 21, 10), (100, 67, 33)):
    print(f"  n={n} k={k}: at least {2 * k - n} in common; safe with up to "
          f"{2 * k - n - 1} corrupt; f={f}, 2k - n >= f + 1: {2 * k - n >= f + 1}")

print("Transactions that can commit on locks of one version, floor((n - b) / (k - b))")
for b in (11, 16):
    print(f"  n=31 k=21 b={b}: {(31 - b) // (21 - b)}")

print("A list of 7 keys stated as n=4, q=3, f=1")
print(f"  accepted: {3 <= 4 and 2 * 3 - 4 >= 1 + 1}; two quorums of 3 among 7 "
      f"share at least {max(0, 2 * 3 - 7)}")

print(f"Certificates with ML-DSA-65 signatures of {SIGNATURE:,} bytes")
for n, k in ((31, 21), (100, 67)):
    size = k * SIGNATURE
    print(f"  n={n}, {k} signatures: {size:,} bytes, {size / 1000:.0f} kB")

print("Smallest s for each l > m/2, s = 2(m - l) + 1, for five arbiters")
print("  " + ", ".join(f"l={l}: s={2 * (5 - l) + 1}" for l in (3, 4, 5)))
