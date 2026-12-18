import problems.math.UnsolvedTargets
import math.GasArrow
import math.FamilyRatios
import math.MajoranaCharge
import math.GravitonDispersion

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

theorem dispersion {G h : ℝ} (hG : 0 < G) (hh : 0 < h) :
    UnsolvedTargets.dispersion (DispersiveWave.frequency (G*h)) G h := by
  refine ⟨1,1,1/2,by norm_num,by norm_num,by norm_num,fun r p hp => ?_⟩
  intro q _ hq
  exact ((TensorWaves.planck_scale_graviton_dispersion hG hh).2.1 r p hp hq).2

#print axioms dispersion

end Theory.SolvedTargets
