import math.D3LightCenter

/-!
# A uniform squeeze for the light two-point function

The full centered trace lies between two nested projections.
Keeping only its single-particle part gives a lower bound. Keeping
all one-hole terms before center subtraction gives an upper bound.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open MatrixOscillator MatrixOscillator.Slater Submodule Finset
open scoped InnerProductSpace

variable {N q : ℕ}

theorem light_as_product (N q : ℕ) [NeZero N] :
    light N q = productState N [q] := by
  apply congrArg (matrixVector N)
  apply Subtype.ext
  simp [tracesFor]

theorem lower_weight (d : 2 ≤ q) (h : q ≤ N) :
    (q:ℝ) * N.descFactorial q ≤ lightWeight N q := by
  let : NeZero N := ⟨by omega⟩
  have u : ‖Slater.single N q‖ ≤ ‖light N q‖ := by
    let : (multi N q).orthogonal.HasOrthogonalProjection := HasOrthogonalProjection.ofCompleteSpace _
    rw [light_as_product,Slater.single]
    exact norm_starProjection_apply_le _ _
  rw [← light_norm]
  refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) u 2)
  rw [single_norm _ d,twoPoint_eq h d,le_div_iff₀ (mass_pos (by omega) (by omega)),sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (le_of_one_div_le_one_div (by positivity : (0:ℝ) < q) (share_floor (by omega) h)) (by positivity)

theorem bare_upper (d : 0 < q) (h : q ≤ N) :
    bare N q ≤ (q:ℝ) * (N+1).ascFactorial q := by
  rw [bare,ite_eq_right d.ne']
  calc
    _ ≤ ∑ _ ∈ Ico (N-q) N, ((N+1).ascFactorial q:ℝ) := by
      apply sum_le_sum
      intro j hj
      exact_mod_cast Nat.ascFactorial_le q (Nat.succ_le_succ (mem_Ico.mp hj).2.le)
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.sub_sub_self h]

theorem below_bare (N q : ℕ) [NeZero N] : lightWeight N q ≤ bare N q := by
  have e : ‖signal N (rawTrace N q)‖^2 = bare N q := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow,← bare_norm]
    symm
    exact inner_self_eq_norm_sq_to_K _
  rw [← light_norm,← light_image,LinearIsometryEquiv.norm_map,← e,Sea.remove]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_orthogonalProjectionOnto_apply_le _ _) _

theorem light_bounds (d : 2 ≤ q) (h : q ≤ N) :
    (q:ℝ) * N.descFactorial q ≤ lightWeight N q ∧
      lightWeight N q ≤ (q:ℝ) * (N+1).ascFactorial q := by
  let : NeZero N := ⟨by omega⟩
  exact ⟨lower_weight d h,le_trans (below_bare N q) (bare_upper (by omega) h)⟩

theorem light_pos (d : 2 ≤ q) (h : q ≤ N) : 0 < lightWeight N q :=
  lt_of_lt_of_le (mul_pos (by positivity) (by exact_mod_cast Nat.descFactorial_pos.mpr h))
    (lower_weight d h)

end
end Theory.Giant.Sea
