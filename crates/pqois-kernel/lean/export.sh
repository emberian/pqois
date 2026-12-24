#!/usr/bin/env bash
# Check the theory and the library with Lean, and write what the crate ships to ../artifacts. Each
# certificate is what leanexport writes for it after the part that is the genesis signature.
set -euo pipefail
cd "$(dirname "$0")"
out=${1:-../artifacts}
mkdir -p "$out"
export LEAN_PATH=.
for m in Pqois Pqois/Machine Pqois/Code Pqois/Library Pqois/Batched Pqois/Codes Pqois/Vectors; do
  lean -o "$m.olean" "$m.lean"
done
genesis=(Pq.Admits Pq.Migrates Pq.carry Pq.Right Pq.kept_of_binding propext Quot.sound Classical.choice
  Nat.add Nat.sub Nat.mul Nat.div Nat.mod Nat.pow Nat.gcd Nat.beq Nat.ble Nat.land Nat.lor Nat.xor
  Nat.shiftLeft Nat.shiftRight Nat.log2)
leanexport Pqois.Vectors -- "${genesis[@]}" > "$out/genesis.ndjson"
lines=$(wc -l < "$out/genesis.ndjson")
shard() {
  local name=$1
  shift
  local whole
  whole=$(leanexport Pqois.Vectors -- "${genesis[@]}" "$@")
  cmp <(head -n "$lines" <<< "$whole") "$out/genesis.ndjson"
  tail -n "+$((lines + 1))" <<< "$whole" > "$out/$name.ndjson"
}
for n in clear batched hall sealed; do shard $n Pq.${n}Code Pq.${n}_admitted; done
shard attested Pq.attestedCode Pq.Verifier2Right Pq.attested_admitted
shard shielded Pq.shieldedCode Pq.Verifier3Right Pq.shielded_admitted
for m in clear:batched:toSplit clear:attested:plainView clear:sealed:plainView batched:clear:splitView \
  batched:attested:splitView batched:sealed:splitView sealed:clear:plainView sealed:shielded:plainView \
  shielded:sealed:plainView; do
  IFS=: read -r old new map <<< "$m"
  shard "$old-$new" "Pq.${map}Code" "Pq.${old}_to_${new}"
done
for n in dead minting leaky; do shard $n Pq.${n}Code Pq.${n}_refuted; done
shard vectors Pq.toy Pq.outcome Pq.keyOf
