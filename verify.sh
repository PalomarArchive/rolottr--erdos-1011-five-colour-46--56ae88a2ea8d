#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
export PYTHONDONTWRITEBYTECODE=1
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"

if [ ! -d ".lake/packages/mathlib/.lake/build" ]; then
  echo "== fetching Mathlib build cache"
  lake exe cache get || echo "(cache fetch unavailable; building from source)"
fi

echo "== building Lean modules (single-threaded, sequential)"
LEAN_NUM_THREADS="$LEAN_NUM_THREADS" lake build Five.Pin
LEAN_NUM_THREADS="$LEAN_NUM_THREADS" lake build Five.Structure
LEAN_NUM_THREADS="$LEAN_NUM_THREADS" lake build Five

echo "== running Lean 4 gate (source scan, leanchecker kernel replay, 44-declaration axiom audit)"
python3 tools/lean_gate.py \
  --root "$PWD" \
  --module Five \
  --module Five.Pin \
  --module Five.Structure \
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
  --theorem Five.smallSides \
  --theorem Five.succ_adj \
  --theorem Five.zero_adj \
  --theorem Five.adj_zero \
  --theorem Five.join_free \
  --theorem Five.matrixSum \
  --theorem Five.joined_count \
  --theorem Five.descend \
  --theorem Five.Example.raise \
  --theorem Five.Example.hard \
  --theorem Five.Example.chrom \
  --theorem Five.Example.free \
  --theorem Five.Example.count \
  --theorem Five.Example.lower \
  --theorem Five.exact46

echo "== verifying certificate.json regeneration from generate.py"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
(cd "$tmp" && python3 "$OLDPWD/generate.py")
cmp -s "$tmp/certificate.json" certificate.json
echo "PASS: generate.py reproduces certificate.json byte-for-byte"

echo "== running standalone finite checker and negative-control self-tests"
python3 -O check.py --self-test
