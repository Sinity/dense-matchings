#!/usr/bin/env bash
# Compile once per module in dependency order, independent of local build products.
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F 'version 4.37.1,' | grep -F '6be762c4573d467cf3159beda61a8e74cc269a36'
build=$(mktemp -d "${TMPDIR:-/tmp}/permanent.XXXXXXXX")
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build"
for name in PathGap FactGap Weights Triangle Block BlockJoin Reserve Matching GraphRecord \
    Rectangle Selection OrderBound Prescribed Checks Twin Seed Family Powers Check Matrix Audit; do
  echo "Checking $name"
  lean -DwarningAsError=true -o "$build/$name.olean" "$name.lean"
done | tee "$build/report"

# Check the printed dependencies of all named public theorems.
awk '
  / depends on axioms: / || / does not depend on any axioms$/ {
    if (seen[$1]++) bad = 1
    n++
    if (/ does not depend on any axioms$/) next
    sub(/^.* depends on axioms: \[/, "")
    sub(/\]$/, "")
    k = split($0, deps, ", ")
    for (i = 1; i <= k; i++)
      if (deps[i] !~ /^(propext|Classical\.choice|Quot\.sound)$/) bad = 1
  }
  END {
    if (bad || n != 125) {print "Unexpected axiom report"; exit 1}
    print n " declarations checked for axiom dependencies."
  }
' "$build/report"
