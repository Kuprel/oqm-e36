#!/bin/bash
# Build this package with plain lean against a prebuilt Mathlib v4.37.1, without lake: compile every
# module with warnings as errors, print the axioms of the 29 compared theorems and of the main
# lemmas, and replay every module in Lean's kernel (leanchecker). It stops at the first failure.
# The defaults are paths on the machine where the proof was checked; override LEAN, PKG or EXTRA.
#   LEAN   the lean 4.37.1 binary (leanchecker is taken from the same directory)
#   PKG    a directory whose subdirectories are built lake packages (mathlib, batteries, ...)
#   EXTRA  extra LEAN_PATH entries, each ending in ':'
set -eu
cd "$(dirname "$0")"
LEAN=${LEAN:-$HOME/.cache/oqm-lean/toolchains/lean-4.37.1-linux/bin/lean}
PKG=${PKG:-$HOME/.cache/oqm-lean/v4.37.1/.lake/packages}
EXTRA=${EXTRA:-}
BIN=$(dirname "$LEAN")
export LEAN_PATH=$PWD/build:${EXTRA}$(ls -d "$PKG"/*/.lake/build/lib/lean | tr '\n' ':')

# All modules, in dependency order.
MODS="E36.Defs E36.TraceNormAux E36.TraceNorm E36.Pure E36.Crossed E36.Main
  E36.DefsMore E36.MoreAnalysis E36.MoreLemma1 E36.MoreKappa E36.MoreCapacity E36.MoreDiamond
  E36.MoreSDPAux E36.MoreSDP E36.MoreCor E36.MoreBridge E36.MoreBall E36.MoreSplit E36.MainMore
  Challenge Solution"
for M in $MODS; do
  F=${M//.//}
  mkdir -p "build/$(dirname "$F")"
  if [ "$M" = Challenge ]; then
    # Challenge.lean states the theorems with `sorry` on purpose. Its only allowed message is the
    # warning "declaration uses `sorry`"; any other warning or error fails the build, also in the
    # form `warning(name):` that Lean uses for messages with a name.
    LOG=$(nice -n 19 "$LEAN" -j1 -DautoImplicit=false \
      -o "build/$F.olean" -i "build/$F.ilean" "$F.lean" 2>&1) || { echo "$LOG"; exit 1; }
    if [ -n "$LOG" ]; then echo "$LOG"; fi
    MSG=': (warning|error)(\([^)]*\))?:'
    if echo "$LOG" | grep -E "$MSG" | grep -qv 'declaration uses `sorry`'; then
      echo "Challenge: unexpected message"
      exit 1
    fi
  else
    nice -n 19 "$LEAN" -j1 -DautoImplicit=false -DwarningAsError=true \
      -o "build/$F.olean" -i "build/$F.ilean" "$F.lean"
  fi
  echo "$M: ok"
done

# The axioms of the 29 theorems of comparator.json and of the main lemmas of version 1, as reached
# from Solution. The check file is written to build/, which is not part of the repository.
THMS="E36.resourceIndependence E36.lemma1 E36.atomicNorm E36.unitBall E36.pureLN
  E36.kappaMaximum E36.kappaBounds E36.capacityValue E36.qExtension E36.splitReference
  E36.rankOne E36.factorization E36.diamondIdentity E36.attainment E36.campbellTight
  E36.fixedAncillas E36.pureFixedAncillas E36.pureResourceIndependence E36.sdpCharacterization
  E36.rankBound E36.kappaMultiplicative E36.additivity E36.kappaSubmultiplicative
  E36.subadditivity E36.localUnitaryInvariance E36.localIsometryInvariance
  E36.basisIndependence E36.transposeConvention E36.traceNormCFC
  E36.mem_upperBounds_assistedGains E36.bddAbove_assistedGains
  E36.separableValues_subset_assistedGains E36.ProductBound.traceNorm_conj_le
  E36.ProductBound.traceNorm_gate_le E36.productBound_of_mem_upperBounds E36.exists_schmidt
  E36.exists_svd"
N=0
{
  printf 'import Solution\n\n'
  for T in $THMS; do printf '#print axioms %s\n' "$T"; N=$((N + 1)); done
} > build/Axioms.lean
AX=$(nice -n 19 "$LEAN" -j1 build/Axioms.lean 2>&1) || { echo "$AX"; exit 1; }
echo "$AX"
# Every theorem must be reported, with no axiom other than the three standard ones.
R=$(echo "$AX" | grep -cE 'depends on axioms|does not depend on any axioms' || true)
if [ "$R" != "$N" ] ||
    echo "$AX" | grep -oE '\[[^]]*\]' | tr -d '[]' | tr ',' '\n' | tr -d ' ' |
      grep -vxE 'propext|Classical\.choice|Quot\.sound' | grep -q .; then
  echo "axioms: unexpected report"
  exit 1
fi

# Replay each module in the kernel, one module per run. leanchecker looks for a program named lean
# on the PATH.
for M in $MODS; do
  PATH=$BIN:$PATH nice -n 19 "$BIN/leanchecker" "$M"
  echo "$M: replayed"
done
echo "leanchecker: ok"
