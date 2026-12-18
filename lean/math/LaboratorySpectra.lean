import math.LaboratoryLimit
import math.YukawaSpectrum
import math.PlanckResponse

/-!
# Laboratory limits and measured energy scales

Resolution errors can be compared before constructing a limiting
state. The collider estimate uses only a bound on the heavy operator
and on the two mixings, without assuming a scalar response.
-/
namespace Theory.LaboratorySpectra
noncomputable section
open Filter Topology LaboratoryLimit QuantumTheory QubitFromModel

section Masses
open YukawaSpectrum

/-- A positive vacuum normalization cannot remove a singular-value
degeneracy, or introduce one. This also applies to three families. -/
theorem distinct_iff {n : ℕ} (Y : Mat n) {v : ℝ} (hv : 0 < v) :
    Function.Injective (mass v Y) ↔ Function.Injective (singular Y) := by
  constructor
  · intro h i j eq
    exact h (by rw [mass,mass,eq])
  · intro h i j eq
    exact h (mul_left_cancel₀ (by positivity : v / Real.sqrt 2 ≠ 0) eq)
end Masses

section Response
open PlanckResponse Scales
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem coupled_bound {P : ℝ} (hp : 0 < P) (H : W →L[ℝ] W) (R : V →L[ℝ] W)
    (A : W →L[ℝ] V) (B : V →L[ℝ] W)
    (solve : ∀ x, H (R x) = B x)
    (gap : ∀ z, P * ‖z‖ ≤ ‖H z‖) (mix : ‖A‖ * ‖B‖ ≤ 1) :
    ‖A.comp R‖ ≤ 1 / P := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [ContinuousLinearMap.comp_apply,one_div,le_inv_mul_iff₀ hp]
  calc
    P * ‖A (R x)‖ ≤ P * (‖A‖ * ‖R x‖) :=
      mul_le_mul_of_nonneg_left (A.le_opNorm _) hp.le
    _ = ‖A‖ * (P * ‖R x‖) := by ring
    _ ≤ ‖A‖ * ‖H (R x)‖ := mul_le_mul_of_nonneg_left (gap _) (norm_nonneg _)
    _ ≤ ‖A‖ * (‖B‖ * ‖x‖) := by
      rw [solve]
      exact mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _)
    _ ≤ ‖x‖ := by rw [← mul_assoc]; exact mul_le_of_le_one_left (norm_nonneg _) mix

theorem response_bound {P δ : ℝ} (hp : 0 < P) (H : W →L[ℝ] W) (R : V →L[ℝ] W)
    (A : W →L[ℝ] V) (B : V →L[ℝ] W)
    (solve : ∀ x, H (R x) = B x)
    (gap : ∀ z, P * ‖z‖ ≤ ‖H z‖) (mix : ‖A‖ * ‖B‖ ≤ 1)
    {x y : V} {E : ℝ} (eq : y = x + E^2 • A (R y)) (energy : E^2 < P)
    (err : E^2 / P ≤ δ * (1 - E^2 / P)) :
    ‖y-x‖ ≤ δ * ‖x‖ :=
  relative_error (A.comp R) eq hp (coupled_bound hp H R A B solve gap mix) energy err
end Response
end
end Theory.LaboratorySpectra
