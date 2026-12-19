import math.LightReadings
import physics.Axioms
import physics.ExperimentalConditions
import physics.FieldCalibration
import physics.VectorReadings

namespace Theory
noncomputable section
open Matrix Set Forces Axioms ExperimentalConditions VectorReadings PhotonEnergy PhotonStability
  PhotonFromStability PhotonAction PhotonElimination MassiveResponse

open LightReadings

namespace LightReadings

variable {M g b d u v q : ℝ}
  {J : Probe} (flux : E102 J)
  (floor : A24 (fun _ : Unit => range (energy M g b d u v))) (heavy : 0 < M)

include flux in
theorem reading (k A : Vec) : response J k A = leading k A := by
  rw [VectorReadings.maxwell flux]
  rfl

include flux floor heavy

/-- Translate the actual calibrated detector reading to the canonical
symbol before using the purely mathematical screening criterion. -/
theorem test_iff : E103 J M g b d u v ↔ u = 0 := by
  obtain ⟨L,lower⟩ := trial_floor floor
  rw [E103, show response J = leading from funext fun k => funext (reading flux k)]
  exact threshold_iff lower heavy

theorem null_wave (detect : E103 J M g b d u v)
    {k A B : Vec} (hk : |ksq k| < M^2) (sol : extremum M g b d u v k 0 A B)
    (visible : ∃ i j, k i * A j - k j * A i ≠ 0) : ksq k = 0 := by
  obtain ⟨L,lower⟩ := trial_floor floor
  have threshold := (threshold_iff lower heavy).mpr ((test_iff flux floor heavy).mp detect)
  exact null_of_threshold lower heavy threshold hk sol visible

omit flux floor heavy in
/-- One derivative detector works for every stable mixing and
nonnegative mass term. The experiment distinguishes the two branches. -/
theorem examples :
    ∃ P : Probe, E102 P ∧
      ∀ M g u : ℝ, 0 < M → g^2 ≤ 1 → 0 ≤ u →
        A24 (fun _ : Unit => range (energy M g (-1) (-g) u 0)) ∧
        (E103 P M g (-1) (-g) u 0 ↔ u = 0) ∧
        (lightMode M g (-1) (-g) u 0 ↔ u = 0) := by
  refine ⟨derivativeProbe,derivative_flux,?_⟩
  intro M g u hm hg hu
  have hL := suffices_for_floor M hu hg
  have lower : A24 (fun _ : Unit => range (energy M g (-1) (-g) u 0)) :=
    fun _ => ⟨0,fun e he => hL e he⟩
  exact ⟨lower,test_iff derivative_flux lower hm,massless_iff hL hm⟩
end LightReadings
end
end Theory
