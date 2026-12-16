import FromAxioms.ResetChart

/-!
# Pullback of the free chiral vacuum

The negative-frequency projection has imaginary kernel
−1/(2π(x−y)) off the diagonal. The mode transforms as a half-density.
The delta part of the covariance is real and will cancel from the
antisymmetric derivative in the stress.
-/
namespace FromAxioms.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

def atten (t : ℝ) := (dslope sinh 0 t)⁻¹

theorem atten_zero : atten 0 = 1 := by simp [atten]

theorem atten_eq {t : ℝ} (ht : t ≠ 0) : atten t = t / sinh t := by
  rw [atten,dslope_of_ne _ ht,slope_def_field,sinh_zero,sub_zero,sub_zero,inv_div]

theorem atten_bounds (t : ℝ) : 0 < atten t ∧ atten t ≤ 1 := by
  rcases lt_trichotomy t 0 with h|rfl|h
  · rw [atten_eq h.ne]
    have hn := sinh_neg_iff.mpr h
    exact ⟨div_pos_of_neg_of_neg h hn,(div_le_one_of_neg hn).mpr (sinh_le_self_iff.mpr h.le)⟩
  · simp [atten_zero]
  · rw [atten_eq h.ne']
    have hp := sinh_pos_iff.mpr h
    exact ⟨div_pos h hp,(div_le_one hp).mpr (self_le_sinh_iff.mpr h.le)⟩

theorem atten_cont : Continuous atten := by
  have hc : Continuous (dslope sinh 0) := continuousOn_univ.mp
    ((continuousOn_dslope univ_mem).mpr ⟨continuous_sinh.continuousOn,differentiableAt_sinh⟩)
  refine hc.inv₀ (fun t h => (atten_bounds t).1.ne' ?_)
  rw [atten,h,inv_zero]

def pv (R u : ℝ) := atten (R*u/2) / (2*π*u)

theorem difference (R : ℝ) (v w : ℝ) :
    x R v - x R w = (2 * exp (-R*(v+w)/2) * sinh (R*(v-w)/2)) / span R := by
  rw [x,x,← sub_div,sinh_eq]
  have h₁ := exp_add (-R*(v+w)/2) (R*(v-w)/2)
  have h₂ := exp_add (-R*(v+w)/2) (-(R*(v-w)/2))
  rw [show -R*(v+w)/2 + R*(v-w)/2 = -R*w by ring] at h₁
  rw [show -R*(v+w)/2 + -(R*(v-w)/2) = -R*v by ring] at h₂
  rw [h₁,h₂]
  ring

theorem half_density {R : ℝ} (hr : 0 < R) (v w : ℝ) :
    √(J R v * J R w) = R * exp (-R*(v+w)/2) / span R := by
  have hp := span_pos hr
  apply (sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).mpr
  rw [J,J]
  have h : exp (-R*(v+w)/2) * exp (-R*(v+w)/2) = exp (-R*v) * exp (-R*w) := by
    rw [← exp_add,← exp_add]
    congr 1
    ring
  field_simp
  simp only [neg_mul,neg_div] at h
  linear_combination h

theorem pullback {R v w : ℝ} (hr : 0 < R) (hn : v ≠ w) :
    √(J R v * J R w) / (2*π*(x R v-x R w)) = pv R (v-w) := by
  have hs := span_pos hr
  have hu := sub_ne_zero.mpr hn
  have hq : R*(v-w)/2 ≠ 0 := by positivity
  have hh := sinh_ne_zero.mpr hq
  rw [pv,atten_eq hq,difference R,half_density hr]
  field_simp


/-- Damped negative-frequency integral in the affine coordinate.
Use the divided difference of x to express the short-distance
regulator d in units of v. -/
def minusSea (a u : ℝ) : ℂ :=
  ∫ ξ : ℝ in Iic 0, Complex.exp (((2*π:ℝ) : ℂ) * (a + u * Complex.I) * ξ)

theorem imaginary {a : ℝ} (ha : 0 < a) (u : ℝ) :
    (minusSea a u).im = -u / (2*π*(a^2+u^2)) := by
  have hr : 0 < (((2*π:ℝ) : ℂ) * (a + u * Complex.I)).re := by
    simp
    positivity
  rw [minusSea,integral_exp_mul_complex_Iic hr]
  simp [Complex.normSq_apply]
  have hp : 0 < a^2+u^2 := by positivity
  field_simp

def regular (R d t : ℝ) := atten (R*t/2) * t / (2*π*(t^2+d^2))

theorem regulated {R d v w : ℝ} (hr : 0 < R) (hd : 0 < d) (hn : v ≠ w) :
    let u := x R v-x R w
    √(J R v * J R w) * (minusSea (d*(u/(v-w))) u).im = -regular R d (v-w) := by
  have hm : StrictMono (x R) := strictMono_of_deriv_pos fun v => by
    rw [(x_rate R v).deriv]
    exact positive hr v
  have hu := sub_ne_zero.mpr (hm.injective.ne hn)
  have ht := sub_ne_zero.mpr hn
  have hp : 0 < (x R v-x R w)/(v-w) := by
    rcases lt_or_gt_of_ne hn with h|h
    · exact div_pos_of_neg_of_neg (sub_neg.mpr (hm h)) (sub_neg.mpr h)
    · exact div_pos (sub_pos.mpr (hm h)) (sub_pos.mpr h)
  dsimp only
  rw [imaginary (mul_pos hd hp),regular]
  have he := pullback hr hn
  rw [pv,div_eq_div_iff (by positivity) (by positivity)] at he
  have he' : √(J R v * J R w) =
      atten (R*(v-w)/2) * (x R v - x R w) / (v-w) := by
    apply (eq_div_iff ht).mpr
    apply mul_left_cancel₀ (show 2*π ≠ 0 by positivity)
    linear_combination he
  rw [he']
  field_simp
  ring

end
end FromAxioms.LocalReset
