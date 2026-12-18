import problems.math.UnsolvedTargets
import math.GasArrow

/-!
# Instances of the archived problem predicates

The constructions live in the mathematical library. This check specializes the
statements in the catalogue to those constructions without importing the
catalogue into the library.
-/
namespace Theory.SolvedTargets

theorem gas : UnsolvedTargets.entropyArrow (fun _ => TestGas.law.real)
    TestGas.occupiedVolume := TestGas.arrow

#print axioms gas

end Theory.SolvedTargets
