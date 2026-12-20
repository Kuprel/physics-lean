import math.D3RiseNorm

/-!
# Isolating the error in the first two projection terms

The remaining terms contain two collective rises. Their preimage
has norm at most four times the input norm divided by N.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open Submodule

variable {N k m : ℕ}

def leading (x : Table N) :=
  x + (-(N:ℂ)⁻¹) • rise N 1 (fall N 1 x)

theorem split_center (x : Table N) (m : ℕ) :
    ∃ b, eliminate N (m+1) x = leading x + rise N 1 (rise N 1 b) := by
  induction m with
  | zero =>
    refine ⟨0,?_⟩
    rw [add_term,start]
    simp [coefficient,leading,div_eq_mul_inv]
  | succ m ih =>
    obtain ⟨b,e⟩ := ih
    refine ⟨b + coefficient N (m+1+1) •
      ((rise N 1 ^ m) ((fall N 1 ^ (m+1+1)) x)),?_⟩
    rw [add_term,e,add_assoc,map_add (rise N 1),map_add (rise N 1),map_smul,map_smul,
      pow_succ' (rise N 1) (m+1),pow_succ' (rise N 1) m,
      Module.End.mul_apply,Module.End.mul_apply]

variable [NeZero N]

theorem leading_bound (h : k ≤ N) (u : 2 ≤ k) :
    ‖signal N (leading (columnTable N k h))‖ ≤
      3 * ‖signal N (columnTable N k h)‖ := by
  rw [leading,map_add,map_smul]
  apply le_trans (norm_add_le _ _)
  rw [norm_smul,norm_neg,norm_inv,Complex.norm_natCast]
  refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_left (first_order_bound h u)
    (by positivity : 0 ≤ (N:ℝ)⁻¹)) _) ?_
  have a : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [mul_comm 2 (N:ℝ),mul_assoc (N:ℝ),inv_mul_cancel_left₀ a]
  exact le_of_eq (by ring)

theorem center_error (h : k ≤ N) (u : 2 ≤ k) :
    ∃ b, (physical N k h).val = leading (columnTable N k h) + rise N 1 (rise N 1 b) ∧
      (N:ℝ) * ‖signal N b‖ ≤ 4 * ‖signal N (columnTable N k h)‖ := by
  have a : ∃ b, (physical N k h).val =
      leading (columnTable N k h) + rise N 1 (rise N 1 b) := by
    cases k with
    | zero => omega
    | succ l => exact split_center _ _
  obtain ⟨b,e⟩ := a
  refine ⟨b,e,(double_rise b).trans ?_⟩
  rw [eq_sub_iff_add_eq'.mpr e.symm,map_sub,physical_signal]
  exact (norm_sub_le _ _).trans ((add_le_add (norm_starProjection_apply_le _ _)
    (leading_bound h u)).trans (le_of_eq (by ring)))

end
end Theory.Giant.Sea
