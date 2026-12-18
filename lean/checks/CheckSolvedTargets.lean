import problems.math.UnsolvedTargets
import math.GasArrow
import math.FamilyRatios
import math.MajoranaCharge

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

theorem families : UnsolvedTargets.families FamilyMixing.attainable :=
  FamilyMixing.families

theorem quartet : UnsolvedTargets.cpQuartet QuarkPhase.exampleMatrix :=
  FamilyMixing.example_violates

#print axioms families
#print axioms quartet

theorem neutrino : UnsolvedTargets.neutrinoCharges := ChargeTests.neutrinoCharges

#print axioms neutrino

end Theory.SolvedTargets
