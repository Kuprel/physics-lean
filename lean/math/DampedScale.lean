import math.DampedEdge
import math.LaplaceUniqueness

/-!
# A measurable family of reduced single-mass measures

The unit-mass law supplies every positive mass by rescaling energy.
Use a separate law at zero, where the change of variables degenerates.
-/
namespace Theory.DampedRadial
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real WilsonHankel LaplaceTests

open RadialShell WilsonInvariant RadialEnergy
variable {A : Data} {μ ν : Measure ℝ} {F : ℝ → ℝ} {m t : ℝ} {B : Set ℝ}

theorem scale_integrand (h : 0 < m) (t x : ℝ) :
    RadialShell.weight 2 t m (m*x) = m^5 * RadialShell.weight 2 (t*m) 1 x := by
  have e : momentum m (m*x) = m*momentum 1 x := by
    rw [momentum,momentum,show (m*x)^2-m^2 = m^2*(x^2-1^2) by ring,
      sqrt_mul (sq_nonneg _),sqrt_sq h.le]
  rw [RadialShell.weight,RadialShell.weight,e,show -t*(m*x) = -(t*m)*x by ring]
  norm_num
  ring

theorem wave_scale (h : 0 < m) (t : ℝ) :
    wave m t = (m^2*√m)*wave 1 (t*m) := by
  have e := integral_comp_mul_left_Ioi' (RadialShell.weight 2 t m) 1 h
  simp only [scale_integrand h,mul_one,smul_eq_mul,integral_const_mul] at e
  rw [wave,wave,kernel,kernel,← e,factor,factor,sqrt_mul' _ h.le]
  ring_nf
  rw [sq_sqrt h.le]
  ring

def unitLaw : Measure ℝ := (represent (wave_positive zero_le_one)).choose
def zeroLaw : Measure ℝ := (represent (wave_positive (le_refl 0))).choose

theorem unit_law : Represents (wave 1) unitLaw :=
  (represent (wave_positive zero_le_one)).choose_spec

theorem zero_law : Represents (wave 0) zeroLaw :=
  (represent (wave_positive (le_refl 0))).choose_spec

def scaleLaw (m : ℝ) := ENNReal.ofReal (m^2*√m) • unitLaw.map (fun y => m*y)

def family (m : ℝ) := if 0 < m then scaleLaw m else zeroLaw

theorem measurable_family : Measurable family := by
  let := unit_law.locally_finite
  have w : Measurable scaleLaw := by
    refine Measure.measurable_of_measurable_coe _ fun s e => ?_
    have b := measurable_measure_prodMk_left (ν:=unitLaw)
      (e.preimage (show Measurable (fun z : ℝ × ℝ => z.1*z.2) by fun_prop))
    have j (x : ℝ) : unitLaw.map (fun y => x*y) s = unitLaw ((fun y => x*y) ⁻¹' s) :=
      Measure.map_apply (by fun_prop) e
    simp only [scaleLaw,Measure.smul_apply,smul_eq_mul,j]
    exact Measurable.mul (by fun_prop) b
  exact Measurable.ite measurableSet_Ioi w measurable_const

theorem scale_law (h : 0 < m) : Represents (wave m) (scaleLaw m) := by
  have b : Measurable (fun y : ℝ => m*y) := by fun_prop
  have e (t : ℝ) (y : ℝ) : -t*(m*y) = -(t*m)*y := by ring
  unfold scaleLaw
  refine ⟨Measure.ae_smul_measure ?_ _,fun t p => ?_,fun t p => ?_⟩
  · rw [ae_map_iff b.aemeasurable measurableSet_Ici]
    exact unit_law.support.mono fun _ v => mul_nonneg h.le v
  · apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    rw [integrable_map_measure (by fun_prop) b.aemeasurable]
    simp only [Function.comp_def,e]
    exact unit_law.finite _ (mul_pos p h)
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    integral_map b.aemeasurable (by fun_prop),wave_scale h,unit_law.value _ (mul_pos p h)]
  simp only [smul_eq_mul,e]

theorem family_law (h : 0 ≤ m) : Represents (wave m) (family m) := by
  rcases h.eq_or_lt with rfl|p
  · simpa [family] using zero_law
  rw [family,if_pos p]
  exact scale_law p

end
end Theory.DampedRadial
