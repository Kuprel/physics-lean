import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# A disk automorphism and its planar Jacobian

The map w ↦ (w+a)/(1+āw) preserves the unit disk. The change of
variables uses its real Jacobian, the squared complex derivative norm.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Complex
open scoped ComplexConjugate

def denom (a w : ℂ) := 1 + conj a * w
def move (a w : ℂ) := (w + a) / denom a w

theorem norm_gap (a w : ℂ) :
    ‖denom a w‖^2 - ‖w + a‖^2 = (1 - ‖a‖^2) * (1 - ‖w‖^2) := by
  simp only [← normSq_eq_norm_sq, denom, normSq_add, normSq_one, normSq_mul,
    normSq_conj, one_mul, conj_re, mul_re, conj_im]
  ring

variable {a w : ℂ}

theorem gap_pos (ha : ‖a‖ < 1) : 0 < 1 - ‖a‖^2 := by nlinarith [norm_nonneg a]

theorem denom_ne (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) : denom a w ≠ 0 := by
  have h := norm_gap a w
  intro h0
  rw [h0, norm_zero] at h
  nlinarith [mul_pos (gap_pos ha) (gap_pos hw), sq_nonneg ‖w+a‖]

theorem move_in (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) : ‖move a w‖ < 1 := by
  rw [move, norm_div, div_lt_one (norm_pos_iff.mpr (denom_ne ha hw))]
  have h := mul_pos (gap_pos ha) (gap_pos hw)
  rw [← norm_gap] at h
  nlinarith [norm_nonneg (w+a), norm_nonneg (denom a w)]

theorem move_back (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) : move (-a) (move a w) = w := by
  have h := denom_ne (show ‖-a‖ < 1 by rwa [norm_neg]) (move_in ha hw)
  rw [move, div_eq_iff h, denom, move]
  have h0 := denom_ne ha hw
  field_simp
  rw [denom, map_neg]
  ring

theorem move_bij (ha : ‖a‖ < 1) : BijOn (move a) (ball 0 1) (ball 0 1) := by
  have hn : ‖-a‖ < 1 := by rwa [norm_neg]
  refine ⟨fun z hz => ?_, fun u hu v hv h => ?_, fun z hz => ?_⟩
  · simpa using move_in ha (show ‖z‖ < 1 by simpa using hz)
  · simpa only [move_back ha (show ‖u‖ < 1 by simpa using hu),
      move_back ha (show ‖v‖ < 1 by simpa using hv)] using congrArg (move (-a)) h
  · have h : ‖z‖ < 1 := by simpa using hz
    exact ⟨move (-a) z, by simpa using move_in hn h, by simpa using move_back hn h⟩

def slope (a w : ℂ) : ℂ := ↑(1 - ‖a‖^2 : ℝ) / denom a w ^ 2

theorem move_deriv (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) :
    HasDerivAt (move a) (slope a w) w := by
  apply (((hasDerivAt_id' w).add_const a).div
    (((hasDerivAt_id' w).const_mul (conj a)).const_add 1) (denom_ne ha hw)).congr_deriv
  rw [slope, Complex.ofReal_sub, Complex.ofReal_one, ← normSq_eq_norm_sq,
    normSq_eq_conj_mul_self, denom]
  ring

theorem real_det (v : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ v).restrictScalars ℝ).det = ‖v‖^2 := by
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars,
    Algebra.norm_complex_eq, Complex.normSq_eq_norm_sq]

def jac (a w : ℂ) := (1 - ‖a‖^2)^2 / (‖denom a w‖^2)^2

theorem move_smul_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ha : ‖a‖ < 1) (g : ℂ → E) :
    (∫ z in ball 0 1, g z) = ∫ w in ball 0 1, jac a w • g (move a w) := by
  have h := move_bij ha
  have k := integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball
    (fun w hw => ((move_deriv ha (show ‖w‖ < 1 by simpa using hw)).hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt) h.injOn g
  rw [h.image_eq] at k
  simp only [real_det, abs_of_nonneg (sq_nonneg (_ : ℝ))] at k
  simp only [slope, norm_div, norm_pow, norm_real,
    Real.norm_eq_abs, div_pow, sq_abs] at k
  exact k

theorem move_integral (ha : ‖a‖ < 1) (g : ℂ → ℝ) :
    (∫ z in ball 0 1, g z) = ∫ w in ball 0 1, jac a w * g (move a w) :=
  move_smul_integral ha g

end
end Theory.Droplet
