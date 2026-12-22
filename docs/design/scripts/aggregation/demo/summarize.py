#!/usr/bin/env python3
"""Print the prover receipts of the demo runs under out/.  python3 -I summarize.py"""
import glob, json, os
here = os.path.dirname(os.path.abspath(__file__))
for run in sorted(glob.glob(os.path.join(here, "out", "demo-*"))):
    print(os.path.basename(run))
    for f in sorted(glob.glob(os.path.join(run, "*.prove.json"))):
        line = [x for x in open(f) if x.startswith("{")][0]
        r = json.JSONDecoder().raw_decode(line)[0]
        print(f"  {os.path.basename(f)[:-11]:<11} {r['parameter_set']} records {r['records']:>5} distinct keys {r['distinct_keys']:>5} "
              f"prove {r['prove_seconds']:.3f} s on {r['rayon_threads']} threads, proof {r['proof_bytes']:,} B")
    print("  " + open(os.path.join(run, "judge.txt")).read().replace("\n", "\n  ").rstrip())
