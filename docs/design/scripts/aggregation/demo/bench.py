#!/usr/bin/env python3
"""Time Dovetail prove/verify on this host.  Run on the build host:
   python3 -I bench.py DOVETAIL_RELEASE_DIR WORKDIR OUT.json
Uses the repository's own generator (distinct keys, one 4-byte message per record) and the CLI's
own timers (prove_seconds, verify_seconds in the JSON receipts).  Each timing is the median of RUNS
fresh processes.  Verification is on one thread unless stated."""
import json, os, shutil, statistics, subprocess, sys, platform

B, W, OUT = sys.argv[1], sys.argv[2], sys.argv[3]
RUNS = 3
GRID = [(s, n, t) for s in ("44", "65") for n in (256, 1024, 4096, 16384) for t in (16, 4, 1)]
os.makedirs(W, exist_ok=True)

def receipt(cmd):
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0:
        raise SystemExit(f"{cmd}: rc={r.returncode}\n{r.stderr[-2000:]}")
    for line in r.stdout.splitlines():
        if line.startswith("{"):
            return json.JSONDecoder().raw_decode(line)[0]
    raise SystemExit("no receipt")

host = platform.node()
cpu = [l.split(":",1)[1].strip() for l in open("/proc/cpuinfo") if l.startswith("model name")]
load = open("/proc/loadavg").read().split()[0]
runs = []
for s, n, t in GRID:
    inp = f"{W}/in-{s}-{n}.bin"
    if not os.path.exists(inp):
        subprocess.run([f"{B}/examples/generate_signed_input", s, str(n), inp], check=True, capture_output=True)
    pv, vv, pb = [], [], 0
    for i in range(RUNS):
        out = f"{W}/b-{s}-{n}-{t}"
        shutil.rmtree(out, ignore_errors=True)
        r = receipt([f"{B}/dovetail", "--parameter-set", s, "prove", "--input", inp, "--records", str(n), "--threads", str(t), "--out", out])
        pv.append(r["prove_seconds"]); pb = r["proof_bytes"]
        v = receipt([f"{B}/dovetail", "--parameter-set", s, "verify", "--proof", f"{out}/proof.bin", "--public", f"{out}/public.bin", "--records", str(n), "--threads", "1"])
        assert v["implemented_checks_passed"] is True
        vv.append(v["verify_seconds"])
    row = {"host": f"{host} ({cpu[0]}, {len(cpu)} vCPU)", "set": s, "records": n, "threads": t,
           "prove_s": statistics.median(pv), "verify_s": statistics.median(vv), "proof_bytes": pb,
           "note": f"median of {RUNS}, distinct keys, load {open('/proc/loadavg').read().split()[0]}"}
    runs.append(row); print(json.dumps(row), flush=True)
    json.dump({"runs": runs, "load_at_start": load}, open(OUT, "w"), indent=1)
