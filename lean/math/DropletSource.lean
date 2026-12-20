import math.SpatialSource
import math.UpperExtension

/-!
# The source induced on the plane by a bulk current

Dualize the spatial extension. At each time the induced source has
integrable tails and conserves the integral of the source. Fubini is
applied to a norm-integrable operator-valued function.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false
open MeasureTheory Real SpatialSource

def poisson (p : Place) (z : ℂ) := π⁻¹ * kernel p.1 (exp p.2) z

theorem poisson_cont : Continuous (Function.uncurry poisson) := by
  unfold Function.uncurry poisson kernel
  fun_prop (disch := intros; positivity)

theorem poisson_pos (p : Place) (z : ℂ) : 0 < poisson p z :=
  mul_pos (inv_pos.mpr pi_pos) (kernel_pos _ (exp_pos _) _)

theorem poisson_int (p : Place) : Integrable (poisson p) :=
  (kernel_integrable p.1 (exp_pos _)).const_mul _

theorem poisson_mass (p : Place) : (∫ z, poisson p z) = 1 := by
  unfold poisson
  rw [integral_const_mul, kernel_mass _ (exp_pos _), inv_mul_cancel₀ pi_ne_zero]

variable (J : Source Place) (t : ℝ)

def spreadSource (p : Place) (z : ℂ) : ℂ := poisson p z • J.val (t,p)
def planeCurrent (z : ℂ) := ∫ p, spreadSource J t p z

theorem spread_cont : Continuous (Function.uncurry (spreadSource J t)) :=
  poisson_cont.smul ((slice_cont J t).comp continuous_fst)

theorem spread_mass (p : Place) : (∫ z, ‖spreadSource J t p z‖) = ‖J.val (t,p)‖ := by
  simp only [spreadSource, norm_smul, Real.norm_eq_abs, abs_of_pos (poisson_pos _ _)]
  rw [integral_mul_const, poisson_mass, one_mul]

theorem spread_int : Integrable (Function.uncurry (spreadSource J t)) (volume.prod volume) := by
  refine (integrable_prod_iff (spread_cont J t).aestronglyMeasurable).mpr
    ⟨ae_of_all _ (fun p => (poisson_int p).smul_const (J.val (t,p))), ?_⟩
  simpa only [Function.uncurry_apply_pair, spread_mass] using (slice_int J t).norm

theorem induced_int : Integrable (planeCurrent J t) := (spread_int J t).integral_prod_right

theorem induced_mass : (∫ z, planeCurrent J t z) = ∫ p, J.val (t,p) := by
  unfold planeCurrent
  rw [← integral_integral_swap (spread_int J t)]
  simp only [spreadSource, integral_smul_const, poisson_mass, one_smul]

theorem induced_cost : (∫ z, ‖planeCurrent J t z‖) ≤ ∫ p, ‖J.val (t,p)‖ := by
  refine (integral_mono (induced_int J t).norm (spread_int J t).integral_norm_prod_right
    (fun z => norm_integral_le_integral_norm _)).trans_eq ?_
  change (∫ z, ∫ p, ‖spreadSource J t p z‖) = _
  rw [← integral_integral_swap (f := fun p z => ‖spreadSource J t p z‖) (spread_int J t).norm]
  simp only [spread_mass]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : ℂ → E}

def planeSmear (A : ℂ → E) (J : Source Place) (t : ℝ) := ∫ z, planeCurrent J t z • A z

omit [CompleteSpace E] in
theorem joint_int (hc : Continuous A) (ha : ∀ z, ‖A z‖ ≤ 1) :
    Integrable (Function.uncurry fun p z => spreadSource J t p z • A z) (volume.prod volume) := by
  refine (spread_int J t).norm.mono'
    ((spread_cont J t).smul (hc.comp continuous_snd)).aestronglyMeasurable
    (ae_of_all _ fun w => ?_)
  simp only [Function.uncurry, norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (ha _)

theorem transfer (hc : Continuous A) (ha : ∀ z, ‖A z‖ ≤ 1) :
    planeSmear A J t = smear J (upper A) t := by
  unfold planeSmear planeCurrent smear
  simp_rw [← integral_smul_const]
  rw [← integral_integral_swap (joint_int J t hc ha)]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  have e (z : ℂ) : spreadSource J t p z • A z =
      J.val (t,p) • (π⁻¹ • (kernel p.1 (exp p.2) z • A z)) := by
    rw [spreadSource, smul_assoc, smul_comm (poisson p z), poisson, mul_smul]
  simp only [e, upper, extend, integral_smul]

end
end Theory.Droplet
