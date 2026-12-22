"""Cost model for three layered designs at n = 1e3 .. 1e6. A model with named constants,
not a measurement. Sources of constants are in the comments; GUESS means no source."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tail import *

OTS    = 952     # one-time hash signature on a vote (prior-art F sec 1.3, via limits.md sec 9)
TICKET = 608     # hash lottery ticket: seed + Merkle path, N = 2^18 (eprint 2022/993 Table 1)
FRAME  = 100     # GUESS: ids, slot, digest
VOTE   = OTS + TICKET + FRAME
ITEM   = 72      # base item (architectures.md sec 2.1)
WIT    = 640     # GUESS: 20-level hash path proving an item's predecessor in the shard root
PATH   = 352     # 11-level path of an item in a 2,000-item batch
SHARE  = 100     # GUESS, as negatives-revisited sec 8.3
SLOTS_PER_DAY = 86400   # GUESS: 1 s slots
NS = (10**3, 10**4, 10**5, 10**6)

def h(b):
    for u, s in ((1e12, "TB"), (1e9, "GB"), (1e6, "MB"), (1e3, "kB")):
        if b >= u:
            return "%.3g %s" % (b / u, s)
    return "%.0f B" % b

print("vote = %d B (one-time signature %d + ticket %d + framing %d)" % (VOTE, OTS, TICKET, FRAME))
print()
print("Reference: one flat agreement among all n (13*n*(n-1) unsigned 48-B messages, limits.md sec 1),")
print("plus a certificate of 2n/3 one-time signatures.")
print("   n        messages     bytes on the wire    certificate")
for n in NS:
    print("   %-8d %-12.3g %-20s %s" % (n, 13 * n * (n - 1), h(13 * n * (n - 1) * 48), h((2 * n // 3 + 1) * OTS)))

print()
print("=" * 78)
print("D1. Witness assembly on a batch (uniqueness / admit-once for a shard of objects)")
cs, q, ck, B = 171, 137, 40, 2000
print("   signers c=%d at quorum %d (0.8): two conflicting certificates need 103 corrupt seats" % (cs, q))
print("   checkers %d (any honest one objects with a short proof); batch of %d items" % (ck, B))
chk_dl = B * (ITEM + WIT)
cert = q * VOTE
print("   per checker: download %s ; per signer: send one vote %s" % (h(chk_dl), h(VOTE)))
print("   certificate %s ; per item: %s of certificate + %s path = %s carried by the owner"
      % (h(cert), h(cert / B), h(PATH), h(cert / B + PATH)))
tot = ck * chk_dl + cs * VOTE + cert
print("   total per batch %s = %s per item (replication %d x); messages per batch about %d"
      % (h(tot), h(tot / B), ck, ck + 2 * cs))
print("   none of this depends on n. What depends on n is how often a party is seated:")
print("   n        seats/day per party (1 shard)   bytes/day per party   shards so each party is seated 1 slot in 100")
for n in NS:
    duty = SLOTS_PER_DAY * (cs + ck) / n
    perday = SLOTS_PER_DAY * (cs * VOTE + ck * chk_dl) / n
    shards = n / ((cs + ck) * 100)
    print("   %-8d %-31.1f %-21s %.1f  (%.0f items/s)" % (n, duty, h(perday), shards, max(shards, 0) * B))

print()
print("=" * 78)
print("D2. Strata: one assembly per slot, two speak-once steps, epoch union checkpoint")
c, q = 171, 137
steps = 2
slot_votes = steps * c * VOTE
cert = q * VOTE
print("   per slot: %d seats x %d steps ; votes %s ; slot certificate %s" % (c, steps, h(slot_votes), h(cert)))
print("   (a) flood: every party hears every vote. (b) subscribe: only seated parties and relays do.")
print("   epoch = n/c slots, so every pool member is seated once per epoch; the union of the epoch's")
print("   commit votes is a quorum of the whole pool.")
print("   n        epoch      (a) per party/day   (a) total/slot   (b) per party/day   total msgs/slot (b)   checkpoint: all slot certs / tree path (fan-in 100)")
for n in NS:
    E = n / c
    a_pp = SLOTS_PER_DAY * slot_votes
    a_tot = n * slot_votes
    b_pp = SLOTS_PER_DAY * (steps * c / n) * slot_votes
    msgs = steps * c * (c + 20)     # each vote reaches c next-step seats and about 20 relays (GUESS)
    full = E * cert
    depth = 1
    while 100 ** depth < E:
        depth += 1
    tree = (depth + 1) * cert
    print("   %-8d %-10s %-19s %-16s %-19s %-21d %s / %s" % (
        n, ("%.0f s" % E) if E < 600 else ("%.0f min" % (E / 60)), h(a_pp), h(a_tot), h(b_pp), msgs, h(full), h(tree)))
print("   confirmation depth (table H of amplify.out): at quorum 0.8, c = 171, one slot is 2^-40 against")
print("   a pool 1/3 corrupt; two slots 2^-80.")

print()
print("=" * 78)
print("D3. Release: dealer-sampled slot keys (negatives-revisited sec 8.3) with layered holders")
H_, k, kp = 64, 28, 26
ct = 166 + 1088 * k
print("   makers per slot H=%d (speak once, erase); sender uses k=%d, needs k'=%d; ciphertext %s at any n" % (H_, k, kp, h(ct)))
print("   secrecy broken if k' of the sender's k makers are corrupt (2^%.0f at 1/3, 2^%.0f at 1/2)"
      % (b2(ln_binom_ge(k, kp, 1/3)), b2(ln_binom_ge(k, kp, 0.5))))
print("   or if the holders' threshold is reached:")
print("     whole pool at 2f+1 of 3f+1 ; or an epoch holder assembly of 800 at 363: 2^%.0f at 1/3, 2^%.0f at 0.4"
      % (b2(ln_binom_ge(800, 363, 1/3)), b2(ln_binom_ge(800, 363, 0.4))))
print("   n        holders = whole pool: total/slot, per party/day   |   holders = 800 seats: total/slot, per party/day")
for n in NS:
    wp_tot = 2 * H_ * n * SHARE
    wp_pp = SLOTS_PER_DAY * 2 * H_ * SHARE
    ha_tot = 2 * H_ * 800 * SHARE
    ha_pp = SLOTS_PER_DAY * ha_tot / n
    print("   %-8d %-12s %-36s %-12s %s" % (n, h(wp_tot), h(wp_pp), h(ha_tot), h(ha_pp)))
