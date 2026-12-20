import math.HusimiWindow

/-!
# A radial measurement on one occupied orbital

The radial factor preserves angular momentum. Its expectation on
level m is a Gaussian integral normalized by π m!.
-/
namespace Theory.Husimi
noncomputable section
set_option autoImplicit false
open MeasureTheory PlaneGaussian Complex
open Real (pi)
open scoped ComplexConjugate

def weightAt (m : ℕ) (z : ℂ) := ‖z‖^(2*m) * gaussian z

def massAt (m : ℕ) := pi * m.factorial

def average (m r : ℕ) (y : ℝ) :=
  (∫ z : ℂ, shade r y z * weightAt m z) / massAt m

theorem massAt_pos (m : ℕ) : 0 < massAt m := mul_pos Real.pi_pos (by positivity)

theorem weightAt_nonneg (m : ℕ) (z : ℂ) : 0 ≤ weightAt m z :=
  mul_nonneg (by positivity) (Real.exp_pos _).le

theorem weightAt_integrable (m : ℕ) : Integrable (weightAt m) := PlaneGaussian.radial_integrable _

theorem weightAt_total (m : ℕ) : (∫ z, weightAt m z) = massAt m := by
  unfold weightAt
  rw [PlaneGaussian.radial,Nat.cast_mul,Nat.cast_ofNat,
    show (2 * (m:ℝ)+2)/2 = (m:ℝ)+1 by ring,Real.Gamma_nat_eq_factorial,massAt]

theorem weighted_integrable (m r : ℕ) {y : ℝ} (hy : 0 < y) :
    Integrable (fun z => shade r y z * weightAt m z) := by
  refine (weightAt_integrable m).mono' ((shade_cont r hy).aestronglyMeasurable.mul
    (weightAt_integrable m).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (shade_bounds r hy z).1 (weightAt_nonneg m z))]
  exact mul_le_of_le_one_left (weightAt_nonneg m z) (shade_bounds r hy z).2

theorem average_bounds (m r : ℕ) {y : ℝ} (hy : 0 < y) :
    0 ≤ average m r y ∧ average m r y ≤ 1 := by
  refine ⟨div_nonneg (integral_nonneg fun z => mul_nonneg
    (shade_bounds r hy z).1 (weightAt_nonneg m z)) (massAt_pos m).le,
    (div_le_one (massAt_pos m)).mpr ?_⟩
  rw [← weightAt_total]
  exact integral_mono (weighted_integrable _ _ hy) (weightAt_integrable _)
    fun z => mul_le_of_le_one_left (weightAt_nonneg m z) (shade_bounds r hy z).2

theorem shade_rotate (r : ℕ) (y : ℝ) (m n : ℕ) (t : ℝ) :
    conj (phase t)^m * phase t^n * (∫ z, (shade r y z:ℂ) * mixed m n z) =
      ∫ z, (shade r y z:ℂ) * mixed m n z := by
  let R := rotation (Circle.exp t)
  rw [← integral_const_mul]
  refine Eq.trans ?_ (R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
    (fun z => (shade r y z:ℂ) * mixed m n z))
  apply integral_congr_ae
  filter_upwards with z
  simp only [mixed,shade,gaussian,R.norm_map]
  change _ = _ * (conj (phase t * z)^m * (phase t * z)^n * _)
  rw [map_mul,mul_pow,mul_pow]
  ring

theorem shade_mixed (m n r : ℕ) (y : ℝ) :
    (∫ z, (shade r y z:ℂ) * mixed m n z) =
      average m r y * (∫ z, mixed m n z) := by
  by_cases h : m = n
  · subst n
    have e (z : ℂ) : mixed m m z = (weightAt m z:ℂ) := by
      rw [mixed,← mul_pow,← normSq_eq_conj_mul_self,normSq_eq_norm_sq,weightAt,
        pow_mul,ofReal_mul]
      simp only [ofReal_pow]
    rw [diagonal,average,ofReal_div]
    simp_rw [e,← ofReal_mul]
    rw [integral_complex_ofReal,show (pi:ℂ) * m.factorial = (massAt m:ℂ) by simp [massAt],
      div_mul_cancel₀ _ (ofReal_ne_zero.mpr (massAt_pos m).ne')]
  rw [off_diagonal h,mul_zero]
  let a := ∫ z, (shade r y z:ℂ) * mixed m n z
  have g : HasDerivAt phase I 0 := by
    simpa [phase] using! (((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const I).cexp)
  have d := (((g.star.pow m).mul (g.pow n)).mul_const a).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun t => (shade_rotate r y m n t).symm))
  have e := d.unique (hasDerivAt_const (0:ℝ) a)
  simp [phase] at e
  have hn : ((n:ℂ) - m) * I ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast Ne.symm h)) I_ne_zero
  exact e.resolve_left fun eq => hn (by linear_combination eq)

end
end Theory.Husimi
