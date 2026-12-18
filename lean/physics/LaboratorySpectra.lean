import physics.PlanckResponse
import math.LaboratorySpectra
import physics.LaboratoryLimit
import math.SpectralBounds

namespace Theory.LaboratorySpectra
noncomputable section
open Filter Topology LaboratoryLimit QuantumConsequences QuantumTheory QubitFromModel

section Response
open PlanckResponse Scales
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem coupled (H : W →L[ℝ] W) (R : V →L[ℝ] W)
    (A : W →L[ℝ] V) (B : V →L[ℝ] W)
    (solve : ∀ x, H (R x) = B x)
    (gap : ∀ z, planckSq * ‖z‖ ≤ ‖H z‖) (mix : ‖A‖ * ‖B‖ ≤ 1) :
    ‖A.comp R‖ ≤ 1 / planckSq :=
  coupled_bound scale_positive H R A B solve gap mix

theorem collider_bound (H : W →L[ℝ] W) (R : V →L[ℝ] W)
    (A : W →L[ℝ] V) (B : V →L[ℝ] W)
    (solve : ∀ x, H (R x) = B x)
    (gap : ∀ z, planckSq * ‖z‖ ≤ ‖H z‖) (mix : ‖A‖ * ‖B‖ ≤ 1)
    {x y : V} {E : ℝ} (eq : y = x + E^2 • A (R y)) (energy : E^2 ≤ (colliderGeV * GeV)^2) :
    ‖y-x‖ ≤ 1.31e-30 * ‖x‖ :=
  response_bound scale_positive H R A B solve gap mix eq (collider_error energy).1
    (collider_error energy).2
end Response

section Histories
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  {F : ℕ → StateCount.System} {V G H : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)}
  {S : Set V} {M : Model ρ S F H} {ops : Family F}
  (rules : Rules M ops) (P : Samples ops A)

theorem convergent (error : A → ℕ → ℝ) (total : ∀ a, Summable (error a))
    (step : ∀ a n, dist (average rules P a n) (average rules P a (n+1)) ≤ error a n) :
    converges rules P :=
  (State.summable_limit (finiteState rules P) id
    (fun a => Submodule.subset_span (Set.mem_range_self a)) error total step).choose

/-- Agreement up to a vanishing calibration error suffices for
invariance of the reconstructed state under every shift. -/
theorem stationary (conv : converges rules P) (shift : ℝ → ℝ → A → A)
    (same : ∀ t u a, Tendsto (fun n => average rules P (shift t u a) n -
      average rules P a n) atTop (𝓝 0)) :
    ∀ t u a, (LaboratoryLimit.limit rules P conv).mean (shift t u a) =
      (LaboratoryLimit.limit rules P conv).mean a :=
  fun t u a => (State.equal_iff (finiteState rules P) atTop conv _ _).mpr (same t u a)
end Histories
end
end Theory.LaboratorySpectra
