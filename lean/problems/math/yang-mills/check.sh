#!/usr/bin/env bash
# Check either public Wilson specification with the foundation toolchain.
set -euo pipefail
source_dir=$(cd "${1:?Supply an October or November Wilson checkout}" && pwd)
cd "$(dirname "$0")/../../.."
project=problems/math/yang-mills
if [[ -f "$source_dir/lean/YangMills/Existence.lean" ]]; then
    source_dir="$source_dir/lean"
fi

common=(CheckWilson CheckTime CheckCompact CheckEnergy CheckHamiltonian CheckMass
        CheckMoments CheckPhases CheckSites CheckEuclidean)
if [[ -f "$source_dir/YangMills/Existence.lean" ]]; then
    version=november
    interfaces=(
        YangMills/Geometry YangMills/FreeFields YangMills/Wightman YangMills/WilsonLattice
        YangMills/CorrelationHierarchy YangMills/OPECoefficientLaws
        YangMills/PhysicalOPE/Tree YangMills/PhysicalOPE/PowerTrees
        YangMills/LatticeFields YangMills/CutoffTrajectory YangMills/StressTensor
        YangMills/VolumeLimit YangMills/FiniteVolume YangMills/Phases
        YangMills/FieldMeasurements YangMills/ShortDistance YangMills/VacuumReconstruction
        YangMills/Existence
    )
    specific=(CheckCopies CheckReplicas CheckNovember CheckMirror CheckSlabs
              CheckQuarter CheckRectangle CheckTorus CheckPositive CheckDrops
              CheckSweeps CheckDecay CheckCuts CheckPanels CheckPartition CheckScale)
else
    version=october
    interfaces=(PublicTheory PublicWilson ChallengeSpec)
    specific=(CheckOctober)
fi
for name in "${interfaces[@]}"; do
    if [[ ! -f "$source_dir/$name.lean" ]]; then
        echo "Missing public definitions in $source_dir/$name.lean" >&2
        exit 1
    fi
done

if [[ -z "${LEAN_PATH:-}" ]]; then
    deps=()
    for name in "${common[@]}" "${specific[@]}"; do
        while read -r module; do
            deps+=("$module")
        done < <(awk '$1 == "import" && $2 ~ /^(math|problems[.]math)[.]/ {print $2}' "$project/$name.lean")
    done
    lake build "${deps[@]}"
    LEAN_PATH=$(lake env printenv LEAN_PATH)
fi
build_dir=$(mktemp -d)
trap 'rm -r -- "$build_dir"' EXIT
export LEAN_PATH="$build_dir:$LEAN_PATH"
mkdir -p "$build_dir/YangMills/PhysicalOPE"
compile() {
    local root=$1 module=$2
    echo "Checking $module"
    lean -j1 -R "$root" -o "$build_dir/$module.olean" "$root/$module.lean"
}
for name in "${interfaces[@]}"; do
    compile "$source_dir" "$name"
done
if [[ "$version" == november ]]; then
    # Use only the public interface. The comparator challenge has a placeholder.
    echo 'import YangMills.Existence' > "$build_dir/ChallengeSpec.lean"
    compile "$build_dir" ChallengeSpec
fi
for name in "${common[@]}" "${specific[@]}"; do
    compile "$project" "$name"
done
echo "Verified ${#common[@]} shared and ${#specific[@]} $version checks."
