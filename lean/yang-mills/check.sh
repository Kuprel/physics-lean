#!/usr/bin/env bash
# From the lean directory, run bash yang-mills/check.sh /path/to/OpenAI-YM-20261028
# The upstream public sources are compiled with this project's toolchain.
set -eu
cd "$(dirname "$0")/.."
source_dir=$(cd "${1:?Supply the upstream Wilson checkout directory}" && pwd)
for name in PublicTheory PublicWilson ChallengeSpec; do
    test -f "$source_dir/$name.lean"
done

if [ -z "${LEAN_PATH:-}" ]; then
    lake build FromAxioms.WilsonClustering FromAxioms.WilsonSpectrum \
      FromAxioms.WilsonLocalization FromAxioms.WilsonTime FromAxioms.SchwartzApprox \
      FromAxioms.StoneSupport FromAxioms.AreaCapacity FromAxioms.NoisyBell \
      FromAxioms.Measurement FromAxioms.Charges
    export LEAN_PATH
    LEAN_PATH=$(lake env printenv LEAN_PATH)
fi
build_dir=$(mktemp -d)
trap 'rm -rf "$build_dir"' EXIT
export LEAN_PATH="$build_dir:$LEAN_PATH"
for name in PublicTheory PublicWilson ChallengeSpec; do
    lean -j2 -R "$source_dir" -o "$build_dir/$name.olean" "$source_dir/$name.lean"
done
lean -j2 -o "$build_dir/UnsolvedTargets.olean" UnsolvedTargets.lean
for name in CheckWilson CheckTime CheckCompact CheckEnergy CheckHamiltonian CheckOctober; do
    lean -j2 -R yang-mills -o "$build_dir/$name.olean" "yang-mills/$name.lean"
done
