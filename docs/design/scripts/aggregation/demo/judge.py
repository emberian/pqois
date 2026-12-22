#!/usr/bin/env python3
"""What a certificate verifier and an accountability judge do with Dovetail bundles.

Run on the machine that holds the bundles:  python3 -I judge.py DIR DOVETAIL_BINARY SET

DIR holds the outputs of bft_scenarios (manifest.json, registry.bin, cut_registry.bin) and one
bundle directory per scenario (qc_a/, qc_b/, tc/, cut/, pad_attack/), each with proof.bin and public.bin
as written by `dovetail prove`.

The Dovetail verifier says only: "for every record (public key, message) of this ordered statement, a
valid signature exists".  Everything a consensus protocol needs beyond that is checked here, from the
statement: which registered keys appear, how many DISTINCT ones signed the exact expected message, and
whether the threshold is met.  Padding records and repeated records are legal in a Dovetail statement.
"""
import json, os, subprocess, sys, time

PK = {"44": 1312, "65": 1952}
HEADER = 28

def statement(path, pk_len):
    b = open(path, "rb").read()
    assert b[:16] == b"DOVETAIL-PUBLIC\x00", "not a Dovetail public statement"
    rows, o = [], HEADER
    while o < len(b):
        pk = b[o:o+pk_len]; o += pk_len
        ln = int.from_bytes(b[o:o+4], "little"); o += 4
        rows.append((pk, b[o:o+ln])); o += ln
    assert o == len(b)
    return rows

def registry(path, pk_len):
    b = open(path, "rb").read()
    assert len(b) % pk_len == 0
    return {b[i:i+pk_len]: i // pk_len for i in range(0, len(b), pk_len)}

def dovetail_verify(binary, pset, bundle, records):
    t = time.perf_counter()
    r = subprocess.run([binary, "--parameter-set", pset, "verify", "--proof", f"{bundle}/proof.bin",
                        "--public", f"{bundle}/public.bin", "--records", str(records), "--threads", "1"],
                       capture_output=True, text=True)
    dt = time.perf_counter() - t
    ok = r.returncode == 0 and '"implemented_checks_passed":true' in r.stdout.replace(" ", "")
    return ok, dt

def signers(rows, reg, message):
    """validator indices of registered keys that appear with exactly this message"""
    return {reg[pk] for pk, msg in rows if msg == message and pk in reg}

def main():
    d, binary, pset = sys.argv[1], sys.argv[2], sys.argv[3]
    pk_len = PK[pset]
    man = json.load(open(f"{d}/manifest.json"))
    n, f, q = man["n"], man["f"], man["q"]
    reg = registry(f"{d}/registry.bin", pk_len)
    out = {"n": n, "f": f, "q": q, "parameter_set": pset}
    print(f"instance: n = {n}, f = {f}, quorum q = {q}, ML-DSA-{pset}")

    certs = {}
    for name, msg in (("qc_a", man["msg_a"].encode()), ("qc_b", man["msg_b"].encode())):
        rows = statement(f"{d}/{name}/public.bin", pk_len)
        ok, dt = dovetail_verify(binary, pset, f"{d}/{name}", len(rows))
        s = signers(rows, reg, msg)
        foreign = sum(1 for pk, m in rows if pk not in reg or m != msg)
        size = os.path.getsize(f"{d}/{name}/proof.bin")
        accept = ok and len(s) >= q and foreign == 0
        certs[name] = s
        print(f"{name}: proof {size:,} B, {len(rows)} records, proof verifies: {ok} ({dt*1e3:.0f} ms incl. process start), "
              f"distinct registered signers of the expected message: {len(s)} (need {q}), other records: {foreign} -> certificate {'ACCEPTED' if accept else 'REJECTED'}")
        out[name] = {"proof_bytes": size, "records": len(rows), "verifies": ok, "distinct_signers": len(s), "accepted": accept}

    both = sorted(certs["qc_a"] & certs["qc_b"])
    expect = man["expected_culprits"]
    print(f"two accepted certificates for conflicting digests in one view: intersection of signer sets = {len(both)} validators "
          f"(f+1 = {f+1}); equals the generator's equivocators: {both == expect}")
    ev = sum(os.path.getsize(f"{d}/{x}/{y}") for x in ("qc_a", "qc_b") for y in ("proof.bin",)) + 2 * (len(man["msg_a"]) + (n + 7) // 8)
    print(f"evidence object: two proofs + two messages + two signer bitmaps = {ev:,} B, convicting {len(both)} validators")
    out["conviction"] = {"culprits": len(both), "matches_expected": both == expect, "evidence_bytes": ev}

    rows = statement(f"{d}/pad_attack/public.bin", pk_len)
    ok, dt = dovetail_verify(binary, pset, f"{d}/pad_attack", len(rows))
    s = signers(rows, reg, man["msg_a"].encode())
    print(f"pad_attack: {len(rows)} records, proof verifies: {ok}; distinct signers {len(s)} (need {q}) -> certificate "
          f"{'ACCEPTED' if ok and len(s) >= q else 'REJECTED'}  (a verifier that counted records would have accepted)")
    out["pad_attack"] = {"verifies": ok, "distinct_signers": len(s), "accepted": ok and len(s) >= q}

    rows = statement(f"{d}/tc/public.bin", pk_len)
    ok, dt = dovetail_verify(binary, pset, f"{d}/tc", len(rows))
    seen = {}
    for pk, msg in rows:
        m = msg.decode()
        if pk in reg and m.startswith("pqois/timeout/v1|inst=7|view=43|high_qc_view="):
            seen[reg[pk]] = max(seen.get(reg[pk], -1), int(m.rsplit("=", 1)[1]))
    hi = max(seen.values())
    print(f"tc: proof {os.path.getsize(f'{d}/tc/proof.bin'):,} B, verifies: {ok}; {len(seen)} distinct signers, each with its own message; "
          f"highest reported QC view {hi}; per-signer statement data {len(seen)*8:,} B -> {'ACCEPTED' if ok and len(seen) >= q else 'REJECTED'}")
    out["tc"] = {"verifies": ok, "distinct_signers": len(seen), "proof_bytes": os.path.getsize(f"{d}/tc/proof.bin")}

    c = man["cut"]; m_, ni, qi = c["instances"], c["n_i"], c["q_i"]
    creg = registry(f"{d}/cut_registry.bin", pk_len)
    rows = statement(f"{d}/cut/public.bin", pk_len)
    ok, dt = dovetail_verify(binary, pset, f"{d}/cut", len(rows))
    good = 0
    for j, head in enumerate(c["heads"]):
        sj = {creg[pk] for pk, msg in rows if msg == head.encode() and pk in creg and creg[pk] // ni == j}
        good += len(sj) >= qi
    size = os.path.getsize(f"{d}/cut/proof.bin")
    lists = m_ * qi * {"44": 2420, "65": 3309}[pset]
    print(f"cut: {m_} instances of {ni} (quorum {qi}): one proof {size:,} B over {c['signatures']} signatures in {len(rows)} records, verifies: {ok} "
          f"({dt*1e3:.0f} ms incl. process start); instances whose head has a full quorum: {good} of {m_}; the same signatures as lists: {lists:,} B ({lists/size:.1f}x)")
    out["cut"] = {"verifies": ok, "instances_with_quorum": good, "instances": m_, "proof_bytes": size, "list_bytes": lists}
    json.dump(out, open(f"{d}/judge.json", "w"), indent=1)

if __name__ == "__main__":
    main()
