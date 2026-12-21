import math.EnergyAverage

/-!
# Using a nonnegative integrable weight in both slots

Normalization can be removed after applying the probability
estimate. The conclusion is a scalar double integral.
-/
namespace Theory.RadialEnergy
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open WilsonForms
variable {X : Type} [MeasurableSpace X] [Nonempty X] {ν : Measure X}
  {K : X → X → ℝ} {M : ℝ} {w : X → ℝ}

def law (ν : Measure X) (w : X → ℝ) := ν.withDensity (fun x => ENNReal.ofReal (w x))

omit [Nonempty X] in
theorem weighted_reading (c : Measurable w) (u : ∀ x, 0 ≤ w x) (f : X → ℝ) :
    ∫ x, f x ∂law ν w = ∫ x, w x * f x ∂ν := by
  rw [law,integral_withDensity_eq_integral_toReal_smul c.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (u _),smul_eq_mul]

theorem weight_nonneg (c : Measurable w) (u : ∀ x, 0 ≤ w x) (a : 0 < ∫ x, w x ∂ν)
    (e : ∀ x, Measurable (K x)) (s : ∀ x y, K x y = K y x)
    (p : ∀ v, 0 ≤ pair K v v) (b : ∀ x y, |K x y| ≤ M) :
    0 ≤ ∫ x, w x * (∫ y, w y * K x y ∂ν) ∂ν := by
  let Z := ∫ x, w x ∂ν
  let r := fun x => w x/Z
  have nz : Z ≠ 0 := a.ne'
  have g : Measurable r := c.div_const _
  have v (x : X) : 0 ≤ r x := div_nonneg (u x) a.le
  have z : ∫ x, r x ∂ν = 1 := by
    rw [show r = (fun x => w x/Z) by rfl,integral_div,div_self nz]
  let μ := law ν r
  have : IsProbabilityMeasure μ := by
    constructor
    have j : Integrable r ν := Integrable.of_integral_ne_zero (by rw [z]; norm_num)
    rw [show μ = ν.withDensity (fun x => ENNReal.ofReal (r x)) by rfl,
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal j (ae_of_all _ v),z,ENNReal.ofReal_one]
  have h (x : X) : Integrable (K x) μ := by
    exact (integrable_const M).mono' (e x).aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact b x y)
  have o : 0 ≤ ∫ x, ∫ y, K x y ∂μ ∂μ := by
    by_cases m : Integrable (fun x => ∫ y, K x y ∂μ) μ
    · exact averaged_nonneg h s p (fun x => (le_abs_self _).trans (b x x)) m
    rw [integral_undef m]
  have k (f : X → ℝ) : ∫ x, f x ∂μ = (∫ x, w x * f x ∂ν)/Z := by
    rw [weighted_reading g v]
    simp only [r,div_mul_eq_mul_div,integral_div]
  simp_rw [k,mul_div_assoc',integral_div] at o
  rwa [le_div_iff₀ a,zero_mul,le_div_iff₀ a,zero_mul] at o

end
end Theory.RadialEnergy
