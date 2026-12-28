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
names=(
  Rainbow.pair
  Rainbow.square
  Rainbow.margins
  Rainbow.terminal
  Rainbow.thin
  Rainbow.assignment
  Rainbow.blockedCost
  Rainbow.normalize
  Rainbow.liftMatching
  Rainbow.two_le
  Rainbow.corner
  Rainbow.load_total
  Rainbow.le_load
  Rainbow.singleton_colour
  Rainbow.count_support
  Rainbow.active_budget
  Rainbow.uncovered
  Rainbow.grid_row
  Rainbow.grid_col
  Rainbow.grid_cost
  Rainbow.budget_lower
  Rainbow.flat_total
  Rainbow.measurements
  Rainbow.no_ray
  Rainbow.rank_or_shrink
  Rainbow.load_restrict
  Rainbow.repeated_mono
  Rainbow.reduce
  Rainbow.cover
  Rainbow.extend_two
  Rainbow.active_nonneg
  Rainbow.grid_nonneg
  Rainbow.piece_sum
  Rainbow.piece_cap
  Rainbow.piece_edge
  Rainbow.outside_load
  Rainbow.outside_size
  Rainbow.outside_two
  Rainbow.finish
  Rainbow.select
  Rainbow.capacitated
  Rainbow.rainbow
  Rainbow.capacity_threshold
  Rainbow.pairs_size
  Rainbow.other
  Rainbow.degree
  Rainbow.star_symm
  Rainbow.bit_line
  Rainbow.bit_row
  Rainbow.bit_colour
  Rainbow.star_pair
  Rainbow.no_star
  Rainbow.sharp
  Rainbow.near
)
{
  echo 'import Rainbow'
  printf '#check %s\n' "${names[@]}"
  printf '#print axioms %s\n' "${names[@]}"
} > Audit.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -j1 Audit.lean | tee audit.log
for name in "${names[@]}"; do
  report=$(grep -F "'$name' " audit.log)
  [[ $report == "'$name' does not depend on any axioms" ]] && continue
  prefix="'$name' depends on axioms: ["
  [[ $report == "$prefix"*"]" ]] || { echo "Missing axiom report for $name" >&2; exit 1; }
  axioms=${report#"$prefix"}
  axioms=${axioms%]}
  for axiom in ${axioms//,/ }; do
    case "$axiom" in
      propext|Classical.choice|Quot.sound) ;;
      *) echo "Unexpected dependency $axiom in $name" >&2; exit 1 ;;
    esac
  done
done
echo "Verified ${#names[@]} theorem reports."
