#!/usr/bin/env bash
# Build the actual imported modules and check the open-target bridges
# without overwriting any existing UnsolvedTargets.olean.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"

case "${1:-}" in
  ""|--batch) ;;
  *) printf 'Usage: bash lean/checks/check-evaporation.sh [--batch]\n' >&2; exit 2 ;;
esac

checks=(
  checks/CheckEvaporationChannel.lean
  checks/CheckEvaporationProblem.lean
  checks/CheckEvaporationOrder.lean
  checks/CheckEvaporationEndpoint.lean
  checks/CheckEvaporationFlux.lean
  checks/CheckEvaporationRecords.lean
  checks/CheckEvaporationErasure.lean
  checks/CheckShellEvaporation.lean
)

modules=()
while IFS= read -r name; do
  modules+=("$name")
done < <(awk '$1 == "import" && $2 ~ /^(math|physics)\./ {print $2}' \
  problems/{math,physics}/UnsolvedTargets.lean problems/math/EvaporationCountermodel.lean "${checks[@]}" | sort -u)
lake build "${modules[@]}"

scratch=$(mktemp -d "$PWD/.lake/evaporation-check.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
export LEAN_PATH="$scratch:$(lake env printenv LEAN_PATH)"
mkdir -p "$scratch/problems/"{math,physics}
lean -o "$scratch/problems/math/EvaporationCountermodel.olean" problems/math/EvaporationCountermodel.lean
for part in math physics; do
  lean -o "$scratch/problems/$part/UnsolvedTargets.olean" "problems/$part/UnsolvedTargets.lean"
done
check_evaporation_file() {
  printf '\nChecking %s\n' "$1"
  lean -DwarningAsError=true "$1" | tee "$scratch/result"
  if grep -Eq 'sorryAx|depends on axioms:.*Lean\.ofReduce' "$scratch/result"; then
    exit 1
  fi
}

if [[ "${1:-}" == --batch ]]; then
  # With a shared import list Lean loads the dependencies only once.
  # Sections keep each file's notation, variables and open namespaces local.
  {
    awk '$1 == "import" && !seen[$2]++' "${checks[@]}"
    for check in "${checks[@]}"; do
      printf '\nsection\n-- %s\n' "$check"
      awk '$1 != "import"' "$check"
      printf '\nend\n'
    done
  } > "$scratch/Checks.lean"
  check_evaporation_file "$scratch/Checks.lean"
else
  for check in "${checks[@]}"; do
    check_evaporation_file "$check"
  done
fi
