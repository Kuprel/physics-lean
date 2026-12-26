import Mathlib
import math.Irreducible

/-!
# A contour kernel for the midpoint of a strip

The reciprocal hyperbolic cosine gives an integrable weight on both
vertical edges. Dividing two extended difference quotients removes
the pole at the centre without a residue computation.
-/
namespace Theory.StripIntegral
noncomputable section
open MeasureTheory Set Filter Complex
open scoped Real Topology FourierTransform

def w (t : ℝ) : ℂ := (Real.cosh (π*t) : ℂ)⁻¹

theorem w_ne (t : ℝ) : w t ≠ 0 :=
  inv_ne_zero (ofReal_ne_zero.mpr (Real.cosh_pos _).ne')

theorem w_cont : Continuous w :=
  (continuous_ofReal.comp (Real.continuous_cosh.comp (continuous_const.mul continuous_id'))).inv₀
    (fun _ => ofReal_ne_zero.mpr (Real.cosh_pos _).ne')

theorem w_norm (t : ℝ) : ‖w t‖ = (Real.cosh (π*t))⁻¹ := by
  rw [w,norm_inv,Complex.norm_real,Real.norm_of_nonneg (Real.cosh_pos _).le]

theorem w_int : Integrable w := by
  have e (s : ℝ) : (Real.cosh s)⁻¹ ≤ 2 * Real.exp (-s) := by
    rw [Real.exp_neg,← div_eq_mul_inv,inv_eq_one_div,
      div_le_div_iff₀ (Real.cosh_pos _) (Real.exp_pos _),Real.cosh_eq]
    linarith [Real.exp_pos (-s)]
  rw [← integrableOn_univ,← Iic_union_Ioi (a := (0:ℝ))]
  apply IntegrableOn.union
  · refine ((integrableOn_exp_mul_Iic Real.pi_pos 0).const_mul 2).mono'
      w_cont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [w_norm]
    simpa only [Real.cosh_neg,neg_neg] using e (-(π*t))
  · refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr Real.pi_pos) 0).const_mul 2).mono'
      w_cont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [w_norm,neg_mul]
    exact e _

def pole (z : ℂ) := sin (z * π)
def quotient (F : ℂ → ℂ) (z : ℂ) := dslope F 0 z / dslope pole 0 z

theorem pole_ne {z : ℂ} (hz : |z.re| ≤ 1/2) : dslope pole 0 z ≠ 0 := by
  by_cases h : z = 0
  · subst z
    have d : HasDerivAt pole ↑π 0 := by
      unfold pole
      simpa using ((hasDerivAt_id' (0:ℂ)).mul_const (π:ℂ)).csin
    rw [dslope_same,d.deriv]
    exact ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [dslope_of_ne _ h,slope_def_field]
  simp only [pole,zero_mul,sin_zero,sub_zero]
  refine div_ne_zero ?_ h
  intro e
  obtain ⟨n,hn⟩ := sin_eq_zero_iff.mp e
  have eq : z = (n : ℂ) := mul_right_cancel₀ (ofReal_ne_zero.mpr Real.pi_pos.ne') hn
  rw [eq,intCast_re] at hz
  have hl : (-1:ℝ) < n := by linarith [(abs_le.mp hz).1]
  have hu : (n:ℝ) < 1 := by linarith [(abs_le.mp hz).2]
  have hn₁ : (-1:ℤ) < n := by exact_mod_cast hl
  have hn₂ : n < (1:ℤ) := by exact_mod_cast hu
  apply h
  rw [eq,show n = 0 by omega,Int.cast_zero]

theorem quotient_eq (F : ℂ → ℂ) {z : ℂ} (h : z ≠ 0) :
    quotient F z = (F z - F 0) / pole z := by
  rw [quotient,dslope_of_ne _ h,dslope_of_ne _ h,slope_def_field,slope_def_field,
    show pole 0 = 0 by simp [pole],sub_zero,sub_zero,div_div_div_cancel_right₀ h]

def middle := {z : ℂ | |z.re| < 1/2}
def closedMiddle := {z : ℂ | |z.re| ≤ 1/2}

structure Smooth (F : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ F middle
  cont : ContinuousOn F closedMiddle

theorem Smooth.of_diff {F : ℂ → ℂ} (d : Differentiable ℂ F) : Smooth F :=
  ⟨d.differentiableOn,d.continuous.continuousOn⟩

theorem Smooth.quot {F : ℂ → ℂ} (d : Smooth F) : Smooth (quotient F) := by
  have o : middle ∈ 𝓝 (0:ℂ) :=
    (isOpen_lt continuous_re.abs continuous_const).mem_nhds (by norm_num)
  have h : middle ⊆ closedMiddle := fun z hz => le_of_lt (show |z.re| < 1/2 from hz)
  have p : Differentiable ℂ pole := by unfold pole; fun_prop
  have q := (Complex.differentiableOn_dslope (c:=0) univ_mem).mpr p.differentiableOn
  refine ⟨((Complex.differentiableOn_dslope o).mpr d.diff).div
    (q.mono (subset_univ _)) (fun z hz => pole_ne (h hz)),?_⟩
  exact ((continuousOn_dslope (mem_of_superset o h)).mpr
    ⟨d.cont,d.diff.differentiableAt o⟩).div (q.continuousOn.mono (subset_univ _))
      (fun z hz => pole_ne hz)

def axis (t : ℝ) : ℂ := t * I

theorem pole_upper (t : ℝ) : pole (1/2 + axis t) = (Real.cosh (π*t) : ℂ) := by
  rw [pole,show (1/2 + axis t) * π = ↑(π*t) * I + ↑π / 2 by
    rw [ofReal_mul,axis]; ring, sin_add_pi_div_two,cos_mul_I,ofReal_cosh]

theorem pole_lower (t : ℝ) : pole (-(1/2) + axis t) = -(Real.cosh (π*t) : ℂ) := by
  rw [pole,show (-(1/2) + axis t) * π = ↑(π*t) * I - ↑π / 2 by
    rw [ofReal_mul,axis]; ring, sin_sub_pi_div_two,cos_mul_I,ofReal_cosh]

theorem pole_bound (z : ℂ) : |z.im * π| ≤ ‖pole z‖ := by
  have e : |z.im * π| ≤ |Real.sinh (z.im * π)| := by
    rcases le_total 0 (z.im * π) with h|h
    · exact (abs_of_nonneg h).le.trans ((Real.self_le_sinh_iff.mpr h).trans (le_abs_self _))
    · rw [abs_of_nonpos h]
      have a := Real.self_le_sinh_iff.mpr (neg_nonneg.mpr h)
      rw [Real.sinh_neg] at a
      exact a.trans (neg_le_abs _)
  apply e.trans
  rw [Real.sinh_eq,abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num),pole,sin,
    norm_div,norm_mul,norm_I,mul_one,norm_ofNat]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simpa [Complex.norm_exp] using
    abs_norm_sub_norm_le (exp (-(z * π) * I)) (exp (z * π * I))

end
end Theory.StripIntegral
