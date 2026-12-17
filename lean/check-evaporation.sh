#!/usr/bin/env bash
# Build the actual imported modules and check the open-target bridges
# without overwriting any existing UnsolvedTargets.olean.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"

case "${1:-}" in
  ""|--batch) ;;
  *) printf 'Usage: bash lean/check-evaporation.sh [--batch]\n' >&2; exit 2 ;;
esac

checks=(
  CheckEvaporationChannel.lean
  CheckEvaporationProblem.lean
  CheckEvaporationOrder.lean
  CheckEvaporationEndpoint.lean
  CheckEvaporationFlux.lean
  CheckEvaporationRecords.lean
  CheckEvaporationErasure.lean
  CheckShellEvaporation.lean
)

modules=()
while IFS= read -r name; do
  modules+=("$name")
done < <(awk '$1 == "import" && $2 ~ /^FromAxioms\./ {print $2}' \
  UnsolvedTargets.lean "${checks[@]}" | sort -u)
lake build "${modules[@]}"

scratch=$(mktemp -d "$PWD/.lake/evaporation-check.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
export LEAN_PATH="$scratch:$(lake env printenv LEAN_PATH)"
lean -o "$scratch/UnsolvedTargets.olean" UnsolvedTargets.lean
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
