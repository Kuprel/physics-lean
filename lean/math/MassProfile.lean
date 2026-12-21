import math.MassIsolation

/-!
# The four-dimensional scalar kernel at positive time

After writing u = t(E−x), the integral of √(E²−x²) exp(−tE)
over energies E ≥ x ≥ 0 factors into exp(−tx) t^(-3/2)
and a positive profile at s = 1/t. We keep any common normalization
in the spectral measure. The even extension in x is immaterial on
nonnegative mass.
-/
namespace Theory.MassProfile
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Filter

def density (x s u : ℝ) := √(u*(s*u + 2*|x|)) * exp (-u)
def profile (x s : ℝ) := ∫ u in Ioi (0:ℝ), density x s u

variable {x s t : ℝ}

theorem density_nonneg (x s u : ℝ) : 0 ≤ density x s u := by
  unfold density
  positivity

theorem density_le (x : ℝ) (b : s ≤ 1) {u : ℝ} (p : 0 < u) :
    density x s u ≤ u * exp (-u) + |x| * exp (-u) := by
  rw [density,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  nlinarith only [mul_le_mul_of_nonneg_right b (sq_nonneg u),sq_nonneg |x|]

theorem integrable (x : ℝ) (b : s ≤ 1) :
    IntegrableOn (density x s) (Ioi (0:ℝ)) := by
  have a : IntegrableOn (fun u : ℝ => u*exp (-u)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_rpow (by norm_num : (-1:ℝ) < 1)
      (by norm_num : (0:ℝ) < 1)
  apply (a.add ((integrableOn_exp_neg_Ioi 0).const_mul |x|)).mono' (by unfold density; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u p
  rw [Real.norm_of_nonneg (density_nonneg _ _ _)]
  exact density_le _ b p

theorem measurable (s : ℝ) : StronglyMeasurable (fun x => profile x s) := by
  have h : Continuous (fun p : ℝ × ℝ => density p.1 s p.2) := by unfold density; fun_prop
  exact h.stronglyMeasurable.integral_prod_right'

theorem nonneg (x s : ℝ) : 0 ≤ profile x s := integral_nonneg (density_nonneg _ _)

theorem pos (a : 0 ≤ s) (b : s ≤ 1) (p : 0 < s ∨ 0 < x) : 0 < profile x s := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall (density_nonneg x s)) (integrable x b)).mpr
  have h : Ioi (0:ℝ) ⊆ Function.support (density x s) := by
    intro u hu
    have v : 0 < u := hu
    apply ne_of_gt
    unfold density
    rcases p with t|t <;> positivity
  rw [Set.inter_eq_self_of_subset_right h,Real.volume_Ioi]
  exact ENNReal.zero_lt_top

theorem monotone (x : ℝ) (a : s ≤ t) (b : t ≤ 1) : profile x s ≤ profile x t := by
  apply integral_mono_ae (integrable x (a.trans b)) (integrable x b)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u h
  have p : 0 ≤ u := (show 0 < u from h).le
  unfold density
  gcongr

theorem floor_value (x : ℝ) (a : 0 ≤ s) (b : s ≤ 1) :
    √s * profile 0 1 ≤ profile x s := by
  rw [profile,← integral_const_mul]
  apply integral_mono_ae ((integrable 0 le_rfl).const_mul _) (integrable x b)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u h
  have p : 0 ≤ u := (show 0 < u from h).le
  rw [density,density,← mul_assoc,← Real.sqrt_mul a,abs_zero,mul_zero,add_zero,one_mul]
  have q : s*(u*u) ≤ u*(s*u + 2*|x|) := by
    nlinarith only [mul_nonneg p (abs_nonneg x)]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt q) (exp_pos _).le

end
end Theory.MassProfile
