import FromAxioms.LaboratoryLimit
import FromAxioms.YukawaSpectrum
import FromAxioms.PlanckResponse
import FromAxioms.PhysicalSources

/-!
# Laboratory limits and measured energy scales

Resolution errors can be compared before constructing a limiting
state. The collider estimate uses only a bound on the heavy operator
and on the two mixings, without assuming a scalar response.
-/
namespace FromAxioms.LaboratorySpectra
noncomputable section
open Filter Topology LaboratoryLimit QuantumConsequences QuantumTheory QubitFromModel

section Histories
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  {F : ℕ → StateCount.System} {V G H : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)}
  {S : Set V} {M : Model ρ S F H} {ops : Family F}
  (rules : Rules M ops) (P : Samples ops A)

theorem convergent (error : A → ℕ → ℝ) (total : ∀ a, Summable (error a))
    (step : ∀ a n, dist (average rules P a n) (average rules P a (n+1)) ≤ error a n) :
    converges rules P := by
  intro a
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_summable_dist
  exact Summable.of_nonneg_of_le (fun _ => dist_nonneg) (step a) (total a)

/-- Agreement up to a vanishing calibration error suffices for
invariance of the reconstructed state under every shift. -/
theorem stationary (conv : converges rules P) (shift : ℝ → ℝ → A → A)
    (same : ∀ t u a, Tendsto (fun n => average rules P (shift t u a) n -
      average rules P a n) atTop (𝓝 0)) :
    ∀ t u a, (LaboratoryLimit.limit rules P conv).mean (shift t u a) =
      (LaboratoryLimit.limit rules P conv).mean a := by
  intro t u a
  exact sub_eq_zero.mp (tendsto_nhds_unique
    ((moments rules P conv _).sub (moments rules P conv a)) (same t u a))

end Histories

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

theorem coupled (H : W →L[ℝ] W) (R : V →L[ℝ] W)
    (A : W →L[ℝ] V) (B : V →L[ℝ] W)
    (solve : ∀ x, H (R x) = B x)
    (gap : ∀ z, planckSq * ‖z‖ ≤ ‖H z‖) (mix : ‖A‖ * ‖B‖ ≤ 1) :
    ‖A.comp R‖ ≤ 1 / planckSq := by
  have hp : 0 < planckSq := lt_of_le_of_lt (sq_nonneg _) planck_energy_value.1
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [ContinuousLinearMap.comp_apply,one_div,le_inv_mul_iff₀ hp]
  calc
    planckSq * ‖A (R x)‖ ≤ planckSq * (‖A‖ * ‖R x‖) :=
      mul_le_mul_of_nonneg_left (A.le_opNorm _) hp.le
    _ = ‖A‖ * (planckSq * ‖R x‖) := by ring
    _ ≤ ‖A‖ * ‖H (R x)‖ := mul_le_mul_of_nonneg_left (gap _) (norm_nonneg _)
    _ ≤ ‖A‖ * (‖B‖ * ‖x‖) := by
      rw [solve]
      exact mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _)
    _ ≤ ‖x‖ := by rw [← mul_assoc]; exact mul_le_of_le_one_left (norm_nonneg _) mix

theorem collider_bound (H : W →L[ℝ] W) (R : V →L[ℝ] W)
    (A : W →L[ℝ] V) (B : V →L[ℝ] W)
    (solve : ∀ x, H (R x) = B x)
    (gap : ∀ z, planckSq * ‖z‖ ≤ ‖H z‖) (mix : ‖A‖ * ‖B‖ ≤ 1)
    {x y : V} {E : ℝ} (eq : y = x + E^2 • A (R y)) (energy : E^2 ≤ (13600 * GeV)^2) :
    ‖y-x‖ ≤ 1.31e-30 * ‖x‖ :=
  collider (A.comp R) eq (coupled H R A B solve gap mix) energy

end Response
end
end FromAxioms.LaboratorySpectra
