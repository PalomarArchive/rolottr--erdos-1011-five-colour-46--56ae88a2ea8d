#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
export PYTHONDONTWRITEBYTECODE=1
export GIT_OPTIONAL_LOCKS=0
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

if [ ! -d ".lake/packages/mathlib/.lake/build" ] || [ ! -d ".lake/packages/erdos1011_five_colour" ]; then
  echo "== fetching Lake packages and Mathlib build cache"
  lake exe cache get || echo "(cache fetch unavailable; building from source)"
fi

echo "== checking that Five46/Challenge.lean copies the definitions word for word and states what Five46/Solution.lean proves (tools/check_statements.py)"
python3 -I -B tools/check_statements.py

echo "== elaborating Five46/Challenge.lean (exactly seven deliberate sorry warnings, nothing else)"
rc=0
lake env lean Five46/Challenge.lean > "$tmp/challenge.log" 2>&1 || rc=$?
cat "$tmp/challenge.log"
[ "$rc" -eq 0 ] || { echo "FAIL: Five46/Challenge.lean did not elaborate (exit $rc)"; exit 1; }
n_sorry="$(grep -cE "declaration uses .sorry." "$tmp/challenge.log" || true)"
[ "$n_sorry" -eq 7 ] || { echo "FAIL: expected 7 sorry warnings in Five46/Challenge.lean, found $n_sorry"; exit 1; }
if grep -E "error|warning" "$tmp/challenge.log" | grep -Ev "declaration uses .sorry." | grep -q .; then
  echo "FAIL: unexpected diagnostics in Five46/Challenge.lean"
  exit 1
fi
echo "PASS: Five46/Challenge.lean elaborates with exactly the seven statement holes"

echo "== building the proof modules and Five46/Solution (single-threaded)"
LEAN_NUM_THREADS="$LEAN_NUM_THREADS" lake build Five
LEAN_NUM_THREADS="$LEAN_NUM_THREADS" lake build Five46.Solution

echo "== running Lean 4 gate (source scan, leanchecker kernel replay, 55-declaration axiom audit)"
python3 -B tools/lean_gate.py \
  --root "$PWD" \
  --module Five \
  --module Five46.Solution \
  --theorem Erdos1011.upper_transfer \
  --theorem Erdos1011.lower_transfer \
  --theorem Five.Ind.sub \
  --theorem Five.cut_symm \
  --theorem Five.cut_split \
  --theorem "Five.cut_split'" \
  --theorem Five.cut_zero \
  --theorem Five.noTri \
  --theorem Five.nb_ind \
  --theorem Five.nb_disj \
  --theorem Five.mem_hit \
  --theorem Five.thin \
  --theorem Five.loss \
  --theorem Five.swapCost \
  --theorem Five.reduce \
  --theorem Five.pair_lt \
  --theorem Five.ind_small \
  --theorem Five.price \
  --theorem Five.ordered \
  --theorem Five.surplus_thm \
  --theorem Five.surplus \
  --theorem Five.cut_univ \
  --theorem Five.square_bound \
  --theorem Five.exists_best \
  --theorem Five.Best.swap \
  --theorem Five.Best.expand \
  --theorem Five.Best.notTwo \
  --theorem Five.Best.total \
  --theorem Five.Best.size \
  --theorem Five.Best.dense \
  --theorem Five.smallSides_thm \
  --theorem Five.smallSides \
  --theorem Five.sides47_of_best \
  --theorem Five.sides47_thm \
  --theorem Five.sides47 \
  --theorem Five.succ_adj \
  --theorem Five.zero_adj \
  --theorem Five.adj_zero \
  --theorem Five.join_free \
  --theorem Five.matrixSum \
  --theorem Five.joined_count \
  --theorem Five.descend_thm \
  --theorem Five.descend \
  --theorem Five.Example.raise \
  --theorem Five.Example.hard \
  --theorem Five.Example.chrom \
  --theorem Five.Example.free \
  --theorem Five.Example.count \
  --theorem Five.Example.lower_thm \
  --theorem Five.Example.lower \
  --theorem Five.exact46_thm \
  --theorem Five.at47_thm \
  --theorem Five.exact46_bridge_thm \
  --theorem Five.exact46 \
  --theorem Five.exact46_of_at47

echo "== checking the types of the seven public theorems in the kernel (tools/lean/CheckStatement.lean)"
lake env lean tools/lean/CheckStatement.lean > "$tmp/statement.log" 2>&1 || { cat "$tmp/statement.log"; echo "FAIL: CheckStatement.lean did not elaborate"; exit 1; }
cat "$tmp/statement.log"
if grep -qE "(^|[^a-zA-Z])error" "$tmp/statement.log"; then echo "FAIL: errors in CheckStatement.lean"; exit 1; fi
n_ax=0
for thm in Five.surplus Five.smallSides Five.sides47 Five.descend Five.Example.lower Five.exact46 Five.exact46_of_at47; do
  # The name is quoted in the "#print axioms" line; matching the quotes keeps
  # Five.exact46 from being satisfied by the line of Five.exact46_of_at47.
  axline="$(grep -F "'$thm' depends on axioms" "$tmp/statement.log" || true)"
  case "$axline" in
    *"' depends on axioms: ["*"]"*)
      extra="$(printf '%s' "$axline" | sed -E 's/.*\[//; s/\].*//' | tr -d ' ' | tr ',' '\n' | grep -vxE 'propext|Classical.choice|Quot.sound' || true)"
      [ -z "$extra" ] || { echo "FAIL: unexpected axioms for $thm: $extra"; exit 1; } ;;
    *) echo "FAIL: no axiom line for $thm"; exit 1 ;;
  esac
  n_ax=$((n_ax+1))
done
[ "$n_ax" -eq 7 ] || { echo "FAIL: expected 7 axiom lines, found $n_ax"; exit 1; }
echo "PASS: the seven public theorems have their expected types and only standard axioms"

echo "== comparing Five46/Solution with Five46/Challenge (lake comparator --config comparator.json)"
LEAN_NUM_THREADS="$LEAN_NUM_THREADS" lake build Five46
LEAN_NUM_THREADS="$LEAN_NUM_THREADS" lake comparator --config comparator.json

echo "== verifying certificate.json regeneration from generate.py"
( cd "$tmp" && python3 "$OLDPWD/generate.py" )
cmp -s "$tmp/certificate.json" certificate.json
echo "PASS: generate.py reproduces certificate.json byte-for-byte"

echo "== running standalone finite checker and negative-control self-tests"
python3 -O check.py --self-test

echo "RESULT: PASS"
