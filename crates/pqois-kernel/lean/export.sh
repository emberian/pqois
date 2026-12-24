#!/usr/bin/env bash
# Check the theory and the library with Lean, and write what the crate ships to ../artifacts. Each
# certificate is what leanexport writes for it after the part that is the genesis signature.
set -euo pipefail
cd "$(dirname "$0")"
out=${1:-../artifacts}
mkdir -p "$out"
export LEAN_PATH=.
# elan has no proxy for leanexport.
PATH="$(lean --print-prefix)/bin:$PATH"
for m in Pqois Pqois/Machine Pqois/Code Pqois/Library Pqois/Batched Pqois/Optimized Pqois/Packed Pqois/Codes Pqois/Vectors; do
  lean -o "$m.olean" "$m.lean"
done
genesis=(Pq.Admits Pq.Migrates Pq.ParetoOptimizes Pq.carry Pq.Right Pq.kept_of_binding
  Pq.MigratesBy Pq.Settles Pq.RightAcross Pq.nothing_waits Pq.lazy_migration_compose Pq.lazy_undo_compose
  Pq.optimizes_compose Pq.skew_committed_step_sound Pq.migratesBy_of_settles propext Quot.sound Classical.choice
  Nat.add Nat.sub Nat.mul Nat.div Nat.mod Nat.pow Nat.gcd Nat.beq Nat.ble Nat.land Nat.lor Nat.xor
  Nat.shiftLeft Nat.shiftRight Nat.log2)
# Lean's own lemmas about words, numbers and lists, which every certificate would otherwise bring along.
genesis+=(BitVec.isLt BitVec.eq_of_toNat_eq BitVec.toNat_inj BitVec.toNat_ofNat Nat.and_le_left Nat.and_le_right
  Nat.and_one_is_mod Nat.and_self Nat.mod_mod Nat.shiftRight_eq_div_pow Nat.lt_succ_iff_lt_or_eq Nat.le_of_not_lt
  Lean.Omega.Int.ofNat_sub_dichotomy Lean.Omega.LinearCombo.coordinate_eval_8 Option.bind_eq_some_iff List.take_length)
# And the library's about the parts that verifiers share, foremost the program that checks a signature.
genesis+=(Pq.signed_iff Pq.hashes_run Pq.conserve_iff Pq.keyed_iff Pq.guarded_iff Pq.ledger_iff Pq.ledger_keeps
  Pq.owned_leaves Pq.gone_left Pq.holds_plain)
leanexport Pqois.Vectors -- "${genesis[@]}" > "$out/genesis.ndjson"
lines=$(wc -l < "$out/genesis.ndjson")
# At most four at a time. A failure of one ends the script when it is waited for.
pids=()
shard() {
  if ((${#pids[@]} == 4)); then
    wait "${pids[0]}"
    pids=("${pids[@]:1}")
  fi
  write "$@" &
  pids+=($!)
}
write() {
  local name=$1
  shift
  local whole
  whole=$(leanexport Pqois.Vectors -- "${genesis[@]}" "$@")
  cmp <(head -n "$lines" <<< "$whole") "$out/genesis.ndjson"
  tail -n "+$((lines + 1))" <<< "$whole" > "$out/$name.ndjson"
}
for n in clear batched hall sealed wordy hostage laden packed flipped; do shard $n Pq.${n}Code Pq.${n}_admitted; done
shard attested Pq.attestedCode Pq.Verifier2Right Pq.attested_admitted
shard shielded Pq.shieldedCode Pq.Verifier3Right Pq.shielded_admitted
for m in clear:batched:toSplit clear:attested:plainView clear:sealed:plainView batched:clear:splitView \
  batched:attested:splitView batched:sealed:splitView sealed:clear:plainView sealed:shielded:plainView \
  shielded:sealed:plainView laden:sealed:plainView flipped:laden:boxedView; do
  IFS=: read -r old new map <<< "$m"
  shard "$old-$new" "Pq.${map}Code" "Pq.${old}_to_${new}"
done
shard wordy-clear Pq.wordyToClearCode Pq.wordy_to_clear
shard laden-packed Pq.ladenToPackedCode Pq.laden_to_packed
shard packed-flipped Pq.packedToFlippedCode Pq.packed_to_flipped
shard openly Pq.openlyCode Pq.openly_settles
shard asking Pq.askingCode Pq.Verifier4Right Pq.asking_settles
shard sealed-flipped Pq.askingCode Pq.Verifier4Right Pq.sealed_by_asking
shard credulous Pq.credulousCode Pq.credulous_refuted
shard ransom-offer Pq.ransomCode Pq.ransom_offer_refuted
shard erasure-offer Pq.taggedCode Pq.clearCode Pq.erasure_refuted
for n in dead minting leaky ransom; do shard $n Pq.${n}Code Pq.${n}_refuted; done
shard vectors Pq.toy Pq.outcome Pq.keyOf Pq.crossingSays
for p in "${pids[@]}"; do wait "$p"; done
