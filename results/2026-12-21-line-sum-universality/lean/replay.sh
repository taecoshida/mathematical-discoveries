#!/usr/bin/env bash
set -euo pipefail
: "${LEAN:?absolute path to Lean 4.37.1 executable}"
: "${MATHLIB:?absolute path to matching Mathlib checkout with built dependencies}"
here="$(cd "$(dirname "$0")" && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$here"/src/*.lean "$work/"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$work:$MATHLIB/.lake/build/lib/lean"
for p in "$MATHLIB"/.lake/packages/*; do
  [ ! -d "$p/.lake/build/lib/lean" ] || LEAN_PATH="$LEAN_PATH:$p/.lake/build/lib/lean"
done
"$LEAN" --version | grep -Fq "version 4.37.1,"
grep -qx 'leanprover/lean4:v4.37.1' "$MATHLIB/lean-toolchain"
cmp "$here/mathlib-lake-manifest.json" "$MATHLIB/lake-manifest.json"
cd "$work"
"$LEAN" --version
while IFS= read -r m; do
  echo "BEGIN $m"
  "$LEAN" -j 1 -DwarningAsError=true -o "$m.olean" "$m.lean"
  echo "PASS $m"
done < "$here/build_order.txt"
echo "ALL MODULES PASS"
