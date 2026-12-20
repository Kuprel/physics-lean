import math.ScatteringResponse
import Mathlib.Analysis.ODE.Gronwall

/-!
# Response near an invariant ray

Compare the full vector Dyson evolution with an explicitly solved
scalar equation. Only the error on the incoming vector is required.
The interaction and the scalar source may be complex.
-/
namespace Theory.ScatteringResponse
noncomputable section
set_option autoImplicit false
open SchrodingerMath SchrodingerMath.Series MeasureTheory Set
open scoped InnerProductSpace

def factor (c : ℝ → ℂ) (a t : ℝ) := Complex.exp (-Complex.I * ∫ s in a..t, c s)

theorem factor_start (c : ℝ → ℂ) (a : ℝ) : factor c a a = 1 := by simp [factor]

theorem factor_deriv {c : ℝ → ℂ} (hc : Continuous c) (a t : ℝ) :
    HasDerivAt (factor c a) (factor c a t * (-Complex.I * c t)) t := by
  have h := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  exact (h.const_mul (-Complex.I)).cexp

theorem factor_cont {c : ℝ → ℂ} (hc : Continuous c) (a : ℝ) : Continuous (factor c a) :=
  continuous_iff_continuousAt.mpr fun t => (factor_deriv hc a t).continuousAt

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {F : Stone.Flow H} {v : H} {V : ℝ → H →L[ℂ] H}

theorem pulse_error (hx : ∀ t, F.U t v = v) (V : ℝ → H →L[ℂ] H) (t : ℝ) (c : ℂ) :
    ‖pulse F V t v - (-Complex.I*c) • v‖ = ‖V t v - c • v‖ := by
  rw [pulse_apply, hx, mul_smul, ← smul_sub, norm_smul, norm_neg, Complex.norm_I,
    one_mul, ← (F.U t).norm_map, map_sub, ← F.add, add_neg_cancel, F.zero, map_smul, hx]

theorem error_rate (hx : ∀ t, F.U t v = v) {t C ε : ℝ} {c : ℂ}
    (hb : ‖V t‖ ≤ C) (he : ‖V t v - c • v‖ ≤ ε) (q : ℂ) (x : H) :
    ‖pulse F V t x - (q * (-Complex.I*c)) • v‖ ≤ C * ‖x - q • v‖ + ‖q‖ * ε := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (q • pulse F V t v) _).trans (add_le_add ?_ ?_)
  · rw [← map_smul, ← map_sub]
    exact (pulse F V t).le_of_opNorm_le ((pulse_bound _ _ _).trans hb) _
  · rw [mul_smul, ← smul_sub, norm_smul, pulse_error hx]
    exact mul_le_mul_of_nonneg_left he (norm_nonneg _)

variable [CompleteSpace H]

theorem close_to_scalar (hx : ∀ t, F.U t v = v) (hV : Regular V) {c : ℝ → ℂ} (hc : Continuous c)
    {a b C D ε : ℝ} (hab : a ≤ b) (hε : 0 ≤ ε)
    (hb : ∀ t ∈ Icc a b, ‖V t‖ ≤ C) (hd : ∀ t ∈ Icc a b, ‖factor c a t‖ ≤ D)
    (he : ∀ t ∈ Icc a b, ‖V t v - c t • v‖ ≤ ε) :
    ‖solution (pulse F V) a v b - factor c a b • v‖ ≤ gronwallBound 0 C (D*ε) (b-a) := by
  let y := solution (pulse F V) a v
  let f (t : ℝ) := y t - factor c a t • v
  let g (t : ℝ) := pulse F V t (y t) - (factor c a t * (-Complex.I*c t)) • v
  have hg (t : ℝ) : HasDerivAt f (g t) t :=
    (rate a v (regular F V hV) t).sub ((factor_deriv hc a t).smul_const v)
  have h0 : ‖f a‖ ≤ 0 := by simp [f, y, initial _ _ (regular F V hV), factor_start]
  have h (t : ℝ) (ht : t ∈ Ico a b) : ‖g t‖ ≤ C * ‖f t‖ + D*ε := by
    have hm := Ico_subset_Icc_self ht
    exact (error_rate hx (hb t hm) (he t hm) (factor c a t) (y t)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hd t hm) hε))
  exact norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t _ => (hg t).continuousAt.continuousWithinAt) (fun t _ => (hg t).hasDerivWithinAt)
    h0 h b (right_mem_Icc.mpr hab)

end
end Theory.ScatteringResponse
