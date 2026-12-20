import math.DiskEvolution

/-!
# Vacuum amplitude from the two-coordinate evolution

The squared complex amplitude times the dth power of the denominator
equals one. Its phase is already fixed by the integral in the solution.
-/
namespace Theory.Squeezing
noncomputable section
set_option autoImplicit false
open Complex
open scoped ComplexConjugate
variable {j : ℝ → ℂ}

theorem factor_square (d : ℕ) (hj : Continuous j) (a b : ℝ) :
    (factor d j a b)^2 * (v j a b)^d = 1 := by
  have der (s : ℝ) :
      HasDerivAt (fun t => (factor d j a t)^2 * (v j a t)^d) 0 s := by
    apply (((factor_rate a hj d s).pow 2).mul ((v_rate a hj s).pow d)).congr_deriv
    rw [disk]
    have hv := v_ne a hj s
    cases d with
    | zero => simp
    | succ d =>
      simp only [Nat.cast_succ, Nat.add_sub_cancel, Pi.pow_apply, show 2-1 = 1 by rfl,
        pow_one, pow_succ (v j a s) d]
      field_simp
      ring
  have h := is_const_of_deriv_eq_zero (fun s => (der s).differentiableAt)
    (fun s => (der s).deriv) b a
  simpa [factor_initial, v, pair_initial a hj] using h

theorem factor_norm (d : ℕ) (hj : Continuous j) (a b : ℝ) :
    ‖factor d j a b‖^2 = (‖v j a b‖^d)⁻¹ := by
  rw [← one_div, eq_div_iff (pow_ne_zero d (norm_ne_zero_iff.mpr (v_ne a hj b)))]
  simpa using congrArg norm (factor_square d hj a b)

end
end Theory.Squeezing
