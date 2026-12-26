#!/usr/bin/env bash
# Check either public Wilson specification with the foundation toolchain.
set -euo pipefail
source_dir=$(cd "${1:?Supply an October or November Wilson checkout}" && pwd)
cd "$(dirname "$0")/../.."
project=physics/yang-mills
if [[ -f "$source_dir/lean/YangMills/Existence.lean" ]]; then
    source_dir="$source_dir/lean"
fi

common=(CheckWilson CheckTime CheckCompact CheckEnergy CheckHamiltonian CheckMass
        CheckMoments CheckPhases CheckSites CheckEuclidean)
if [[ -f "$source_dir/YangMills/Existence.lean" ]]; then
    version=november
    interfaces=(YangMills/PerturbativeMatching)
    specific=(CheckCopies CheckReplicas CheckNovember CheckMirror CheckSlabs
              CheckQuarter CheckRectangle CheckTorus CheckPositive CheckDrops
              CheckSweeps CheckDecay CheckCuts CheckPanels CheckPartition CheckScale
              CheckMatched CheckWindow CheckSlide CheckBend CheckRates CheckCutoff
              CheckGrade CheckUniform CheckForm CheckHalf CheckDirection CheckStress
              CheckReturn CheckShell CheckWard CheckTransport CheckStressGap
              CheckEnergyDensity CheckDensity CheckAngular CheckPower CheckExcess
              CheckMassRate CheckWick CheckUV CheckStrictMass CheckUnit CheckBlocking
              CheckIndependent CheckFaces CheckScreening CheckLoss CheckAverage
              CheckMarker CheckEquivariance CheckReadout CheckLayers CheckDoubling
              CheckSpatial CheckWidth CheckOffsets CheckWidthRate CheckDiffusion
              CheckSpatialUniform CheckLinearCrossing CheckFirstZero CheckRadialDrop
              CheckFluxDrop CheckBendRate CheckStrongCrossing CheckSpatialDoubling
              CheckDropThreshold
              CheckRegions CheckBands CheckAdjoint CheckColorWalk CheckStrip CheckExcursions CheckAdjointDecay CheckSmallTurns CheckLinkCost CheckSpaced CheckCheapTurns CheckBareLayers CheckBareDecay CheckWalkLimit CheckSupportRadius CheckMarkerTail CheckGas CheckGasExchange CheckNormalized CheckReference CheckGasBudgets CheckOverlap CheckCrossing CheckTransferCost CheckStage CheckAnchored CheckOmissions CheckStable CheckBadField CheckFlagPeak CheckFailure CheckTrigger CheckCrowding CheckVolumeCost CheckSeam CheckPlaneSteps
              CheckWallResponse CheckWallLag CheckWallArray CheckWallGradient
              CheckSideMirror CheckPairScore CheckPairedWalls
              CheckSingleScale CheckOnePair CheckWallSector CheckSectorScore CheckSectorTest
              CheckThreeReadings CheckSpatialFloor CheckSpreadScore CheckOddCopies CheckOddTest
              CheckOddProjection
              CheckPrediction CheckFarPrediction CheckPlaneCover CheckAudit)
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

# A check that no list names would never be compiled.
for file in "$project"/Check*.lean; do
    name=${file##*/}
    name=${name%.lean}
    if ! grep -qwE "$name|${name%Values}" "$project/check.sh"; then
        echo "Add $file to a list in $project/check.sh" >&2
        exit 1
    fi
done

# Nothing below would notice the loss of the audit of the fixed values.
if [[ ! -f "$project/CheckAuditValues.lean" ]]; then
    echo "Missing check $project/CheckAuditValues.lean" >&2
    exit 1
fi

# CheckX.lean has the statements, CheckXValues.lean the ones with fixed values.
found=()
for name in "${common[@]}" "${specific[@]}"; do
    before=${#found[@]}
    for file in "$project/$name.lean" "$project/${name}Values.lean"; do
        if [[ -f "$file" ]]; then found+=("$file"); fi
    done
    if (( ${#found[@]} == before )); then
        echo "Missing check $name" >&2
        exit 1
    fi
done

# A check comes after the checks that it imports.
sources=()
while read -r name; do
    sources+=("$project/$name.lean")
done < <(for file in "${found[@]}"; do
    name=${file##*/}
    name=${name%.lean}
    echo "$name $name"
    awk -v name="$name" '$1 == "import" && $2 ~ /^Check/ {print $2, name}' "$file"
done | tsort)

if [[ -z "${LEAN_PATH:-}" ]]; then
    deps=()
    while read -r module; do
        deps+=("$module")
    done < <(awk '$1 == "import" && $2 ~ /^(math|physics)[.]/ {print $2}' "${sources[@]}" | sort -u)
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
    shift 2
    lean -j1 "$@" -R "$root" -o "$build_dir/$module.olean" "$root/$module.lean"
}
if [[ "$version" == november ]]; then
    public="$build_dir/public"
    python3 "$project/matching.py" "$source_dir" "$public" > "$build_dir/modules"
    while read -r name; do
        mkdir -p "$build_dir/$(dirname "$name")"
        compile "$public" "$name" -Dbackward.isDefEq.respectTransparency=false \
            -DmaxHeartbeats=0 -DmaxRecDepth=4096
    done < "$build_dir/modules"
    # Import the public definitions only. The comparator challenge has a placeholder.
    echo 'import YangMills.Existence' > "$build_dir/ChallengeSpec.lean"
    compile "$build_dir" ChallengeSpec
else
    for name in "${interfaces[@]}"; do
        compile "$source_dir" "$name"
    done
fi
for file in "${sources[@]}"; do
    name=${file##*/}
    compile "${file%/*}" "${name%.lean}"
done
echo "Verified ${#common[@]} shared and ${#specific[@]} $version checks."
