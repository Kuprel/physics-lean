import Mathlib
import math.Irreducible

/-!
# Why projective state distance alone has no timelike directions

For any normalized state family the second-order loss of transition
probability is nonnegative whenever the directional limit exists.
This obstruction applies to the direct infinitesimal distance construction.
It imposes no restriction on inverse problems using a propagation law.
-/

namespace Theory.OverlapGeometry
open Filter Topology
open scoped InnerProductSpace

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- No differentiability of the state representatives is needed. -/
theorem nonnegative (ψ : ℝ → H) (unit : ∀ t, ‖ψ t‖ = 1) {a : ℝ}
    (loss : Tendsto (fun t => (1 - ‖⟪ψ 0,ψ t⟫_ℂ‖ ^ 2) / t ^ 2) (𝓝[≠] 0) (𝓝 a)) :
    0 ≤ a := by
  apply ge_of_tendsto loss
  refine Eventually.of_forall fun t => div_nonneg (sub_nonneg.mpr ?_) (sq_nonneg _)
  have p : ‖⟪ψ 0,ψ t⟫_ℂ‖ ≤ 1 := by
    simpa [unit] using norm_inner_le_norm (𝕜 := ℂ) (ψ 0) (ψ t)
  exact pow_le_one₀ (norm_nonneg _) p

/-- An indefinite interval cannot equal this probability loss in all
directions, even if an independent path is allowed for each direction. -/
theorem no_negative_direction (g : V → ℝ) (timelike : ∃ v, g v < 0) :
    ¬ ∃ ψ : V → ℝ → H, (∀ v t, ‖ψ v t‖ = 1) ∧
      ∀ v, Tendsto (fun t => (1 - ‖⟪ψ v 0,ψ v t⟫_ℂ‖ ^ 2) / t ^ 2)
        (𝓝[≠] 0) (𝓝 (g v)) := by
  obtain ⟨v,neg⟩ := timelike
  rintro ⟨ψ,h,l⟩
  exact neg.not_ge (nonnegative (ψ v) (h v) (l v))

end Theory.OverlapGeometry
