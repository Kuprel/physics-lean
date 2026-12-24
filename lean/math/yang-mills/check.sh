#!/usr/bin/env bash
# Check either public Wilson specification with the foundation toolchain.
set -euo pipefail
source_dir=$(cd "${1:?Supply an October or November Wilson checkout}" && pwd)
cd "$(dirname "$0")/../.."
project=math/yang-mills
values=physics/yang-mills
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
for file in "$project"/Check*.lean "$values"/Check*.lean; do
    name=${file##*/}
    name=${name%.lean}
    if [[ "$file" == "$values/"* ]]; then name="$name|${name%Values}"; fi
    if ! grep -qwE "$name" "$project/check.sh"; then
        echo "Add $file to a list in $project/check.sh" >&2
        exit 1
    fi
done

# Nothing below would notice the loss of the axiom audit of the physics half.
if [[ ! -f "$values/CheckAuditValues.lean" ]]; then
    echo "Missing check $values/CheckAuditValues.lean" >&2
    exit 1
fi

# Keep the order of the public checks in both layers. A mixed check
# imports its own mathematical part as well as earlier specializations.
sources=()
for name in "${common[@]}" "${specific[@]}"; do
    if [[ -f "$project/$name.lean" ]]; then
        sources+=("$project/$name.lean")
    elif [[ ! -f "$values/$name.lean" ]]; then
        echo "Missing check $name" >&2
        exit 1
    fi
done
for name in "${common[@]}" "${specific[@]}"; do
    for file in "$values/$name.lean" "$values/${name}Values.lean"; do
        if [[ -f "$file" ]]; then sources+=("$file"); fi
    done
done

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
