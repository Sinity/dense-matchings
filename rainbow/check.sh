#!/usr/bin/env bash
# From the pinned Lake project, run lake env bash /path/to/check.sh.
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)/Rainbow.lean"
lean --version | grep -F 'version 4.37.1,'
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cp "$src" "$out/Rainbow.lean"
cd "$out"
sha256sum Rainbow.lean
lean -j1 -o Rainbow.olean Rainbow.lean
names=(Rainbow.{pair,square,margins,terminal})
{
  echo 'import Rainbow'
  printf '#check %s\n' "${names[@]}"
  printf '#print axioms %s\n' "${names[@]}"
} > Audit.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -j1 Audit.lean | tee audit.log
for name in "${names[@]}"; do
  grep -Fxq "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.log ||
    { echo "Missing or unexpected axiom report for $name" >&2; exit 1; }
done
echo "Verified ${#names[@]} theorem reports."
