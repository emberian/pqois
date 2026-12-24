#!/usr/bin/env bash
# Whether vendor/con-ron-core is the pinned commit of con-ron with con-ron-core.patch applied, and nothing else.
set -euo pipefail
cd "$(dirname "$0")"
rev=204009c7a601a060ccbbfb5c823013f36bf48591
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
git -C "$tmp" init -q
git -C "$tmp" fetch -q --depth 1 "${1:-https://github.com/leanprover/con-ron}" "$rev"
git -C "$tmp" archive FETCH_HEAD crates/con-ron-core LICENSE | tar -x -C "$tmp"
cp "$tmp/LICENSE" "$tmp/crates/con-ron-core/LICENSE"
patch -s -p1 -d "$tmp/crates/con-ron-core" < con-ron-core.patch
diff -r "$tmp/crates/con-ron-core" con-ron-core
echo "con-ron-core is $rev with the patch"
