import Mathlib
import math.Irreducible

/-!
# Summing orthogonal words

Only square summability is needed. Two different towers may have
nonzero overlaps at equal degrees. Their inner product is the sum
of the equal-degree terms.
-/
namespace Theory.WordSummation
noncomputable section
set_option autoImplicit false
open Submodule Filter Topology
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {u v : ℕ → H}

theorem orthogonal [CompleteSpace H]
    (p : ∀ i j, i ≠ j → ⟪u i,u j⟫_ℂ = 0) :
    Summable u ↔ Summable (fun i => ‖u i‖ ^ 2) := by
  let S (i : ℕ) := ℂ ∙ u i
  let w (i : ℕ) : S i := ⟨u i,Submodule.mem_span_singleton_self _⟩
  have a : OrthogonalFamily ℂ (fun i => S i) (fun i => (S i).subtypeₗᵢ) := by
    intro i j n x y
    obtain ⟨c,h⟩ := Submodule.mem_span_singleton.mp x.property
    obtain ⟨d,k⟩ := Submodule.mem_span_singleton.mp y.property
    change ⟪x.val,y.val⟫_ℂ = 0
    rw [← h,← k,inner_smul_left,inner_smul_right,p i j n,mul_zero,mul_zero]
  exact a.summable_iff_norm_sq_summable w

theorem diagonal (p : ∀ i j, i ≠ j → ⟪u i,v j⟫_ℂ = 0)
    (a : Summable u) (b : Summable v) :
    HasSum (fun i => ⟪u i,v i⟫_ℂ) ⟪∑' i, u i,∑' i, v i⟫_ℂ := by
  have c : Tendsto (fun s : Finset ℕ => ∑ i ∈ s, u i) atTop (𝓝 (∑' i, u i)) := a.hasSum
  have d : Tendsto (fun s : Finset ℕ => ∑ i ∈ s, v i) atTop (𝓝 (∑' i, v i)) := b.hasSum
  have z := c.inner (𝕜 := ℂ) d
  refine z.congr' ?_
  filter_upwards with s
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_sum,Finset.sum_eq_single_of_mem i hi (fun j _ e => p i j e.symm)]

theorem complex_squares [CompleteSpace H]
    (p : ∀ i j, i ≠ j → ⟪u i,u j⟫_ℂ = 0)
    (a : Summable (fun i => ⟪u i,u i⟫_ℂ)) : Summable u := by
  rw [orthogonal p]
  apply Complex.summable_ofReal.mp
  refine a.congr fun i => ?_
  rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

end
end Theory.WordSummation
