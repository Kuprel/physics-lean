import math.ScatteringResponse
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Recovering every Dyson coefficient from small complex amplitudes

The radius of the response series along each compact source is infinite.
In particular equality near zero determines even the coefficients of
arbitrarily high order.
-/
namespace Theory.ScatteringResponse
noncomputable section
set_option autoImplicit false
open SchrodingerMath.Series Filter Topology
open FormalMultilinearSeries (ofScalars ofScalars_norm ofScalars_apply_eq radius_eq_top_of_summable_norm)
open scoped InnerProductSpace NNReal ENNReal

theorem entire {c : ℕ → ℂ} {f : ℂ → ℂ} (h : ∀ z : ℂ, HasSum (fun k => c k * z^k) (f z)) :
    HasFPowerSeriesOnBall f (ofScalars ℂ c) 0 ∞ := by
  refine ⟨?_,by simp,fun {z} _ => ?_⟩
  · apply le_of_eq
    symm
    apply radius_eq_top_of_summable_norm
    intro r
    simpa only [ofScalars_norm, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg r.coe_nonneg] using (h (r:ℝ)).summable.norm
  · simpa only [ofScalars_apply_eq, zero_add, smul_eq_mul] using h z

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (F : Stone.Flow H) {V : ℝ → H →L[ℂ] H}

omit [CompleteSpace H] in
theorem term_scale (V : ℝ → H →L[ℂ] H) (a : ℝ) (x : H) (z : ℂ) (k : ℕ) (t : ℝ) :
    term (z • V) a x k t = z^k • term V a x k t := by
  induction k generalizing t with
  | zero => simp [term]
  | succ k ih =>
    simp only [term, Pi.smul_apply, smul_apply, ih, map_smul, smul_smul,
      intervalIntegral.integral_smul, pow_succ]

omit [CompleteSpace H] in
theorem pulse_scale (V : ℝ → H →L[ℂ] H) (z : ℂ) :
    pulse F (z • V) = z • pulse F V := by
  ext t x
  simp only [pulse_apply, Pi.smul_apply, smul_apply, map_smul]
  rw [smul_comm]

def coefficient (V : ℝ → H →L[ℂ] H) (x : H) (R : ℝ) (k : ℕ) :=
  ⟪x,term (pulse F V) (-R) x k R⟫_ℂ

theorem response_series (h : Regular V) {R : ℝ} (off : ∀ t, R ≤ |t| → V t = 0) (x : H) :
    HasFPowerSeriesOnBall (fun z : ℂ => response F (z • V) x)
      (ofScalars ℂ (coefficient F V x R)) 0 ∞ := by
  apply entire
  intro z
  have hz : Regular (z • V) := fun y => continuous_const.smul (h y)
  have sil (t : ℝ) (ht : R ≤ |t|) : (z • V) t = 0 := by simp [off t ht]
  have e := complete_series F _ hz sil x
  simp only [pulse_scale, term_scale, inner_smul_right] at e
  simpa only [coefficient, mul_comm (z^_)] using e

end
end Theory.ScatteringResponse
