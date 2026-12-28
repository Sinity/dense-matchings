#!/usr/bin/env bash
# In a Lake project with the pinned Mathlib, run: lake env bash /path/to/check.sh
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
lean --version | grep -F 'version 4.37.1,'
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf
test -z "$(git -C .lake/packages/mathlib status --porcelain --untracked-files=no)"
(cd "$src" && sha256sum -c SHA256SUMS)
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
mkdir "$out/DenseMatchings"
cp "$src/Coupling.lean" "$src/Audit.lean" "$out/"
cp "$src"/DenseMatchings/*.lean "$out/DenseMatchings/"
cd "$out"
export LEAN_PATH="$PWD:$LEAN_PATH"
if grep -rnwE 'sorry|admit|axiom|native_decide|unsafe|opaque|implemented_by|extern' --include='*.lean' .; then
  echo 'Forbidden word' >&2; exit 1
fi
# compile each module once its imports are compiled, with up to four threads in all
mapfile -t todo < <(printf '%s\n' Coupling.lean DenseMatchings/*.lean | sed 's/\.lean$//')
total=${#todo[@]}
while ((${#todo[@]})); do
  ready=(); later=()
  for m in "${todo[@]}"; do
    ok=1
    for i in $(sed -nE 's/^import (Coupling|DenseMatchings\..*)$/\1/p' "$m.lean" | tr . /); do
      [ -f "$i.olean" ] || ok=0
    done
    if ((ok)); then ready+=("$m"); else later+=("$m"); fi
  done
  ((${#ready[@]})) || { echo 'Missing import' >&2; exit 1; }
  par=$((${#ready[@]} < 4 ? ${#ready[@]} : 4))
  printf '%s\n' "${ready[@]}" | xargs -P "$par" -I{} lean -j$((4 / par)) -o {}.olean {}.lean 2>&1 | tee -a build.log
  for m in "${ready[@]}"; do test -f "$m.olean"; done
  todo=("${later[@]}")
done
# the published Coupling.lean has two linter warnings, the new modules have none
if grep -E 'error|warning' build.log | grep -v '^Coupling.lean:.*warning'; then exit 1; fi
echo "Compiled $total modules."
lean -j1 Audit.lean | tee audit.log
names=(Coupling.fibers DenseMatchings.{main,plain,least_attained,complete_count,count_partitions,above,lower_uniform,uniform,below})
for name in "${names[@]}"; do
  grep -Fxq "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.log ||
    { echo "Missing or unexpected axiom report for $name" >&2; exit 1; }
done
echo "Verified ${#names[@]} axiom reports."
if [ "${KERNEL:-0}" = 1 ]; then
  # a second check of every declaration by the kernel, in one process because it needs much memory
  leanchecker Coupling $(printf '%s\n' DenseMatchings/*.lean | sed 's/\.lean$//' | tr / .)
  echo 'leanchecker accepted all modules.'
fi
