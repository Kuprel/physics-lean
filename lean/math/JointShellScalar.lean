import math.JointShellVisibility

/-!
# Integrating the scalar contribution to the conserved energy density

Use the positive scalar weight before projecting to energy. The two
densities supply the fifth power of spatial momentum.
-/
namespace Theory.JointShell
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory Real
open scoped InnerProductSpace Classical

variable {μ : Measure ℝ} {F : ℝ → ℝ} {Q : Measure (ℝ × ℝ)}
  {t r x : ℝ} {f : ℝ × ℝ → ℝ}

def scalar (μ : Measure ℝ) := (shells μ).withDensity scalarWeight

def integrand (f : ℝ × ℝ → ℝ) (y : ℝ × ℝ) :=
  density 0 1 y * ((scalarWeight y).toReal * f y)

theorem integrand_finite (h : Integrable f (scalar μ)) :
    Integrable (integrand f) (μ.prod (volume : Measure ℝ)) := by
  rw [scalar,integrable_withDensity_iff_integrable_smul' scalar_meas
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),shells,
    integrable_withDensity_iff_integrable_smul' (density_meas 0 1).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
  unfold integrand
  simpa only [Pi.smul_apply,smul_eq_mul,ENNReal.toReal_ofReal (density_nonneg _ _ _)] using h

theorem split_scalar [SFinite μ] (h : Integrable f (scalar μ)) :
    (∫ y, f y ∂scalar μ) = ∫ x, ∫ E, integrand f (x,E) ∂volume ∂μ := by
  rw [scalar,integral_withDensity_eq_integral_toReal_smul scalar_meas
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),shells,
    integral_withDensity_eq_integral_toReal_smul (density_meas 0 1).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (density_nonneg _ _ _)]
  exact integral_prod (integrand f) (integrand_finite h)

def damp (r : ℝ) (y : ℝ × ℝ) := exp (-r*y.2)

theorem integrand_damp (r : ℝ) (q : 0 ≤ x) :
    (fun E => integrand (damp r) (x,E)) =
      (Ioi x).indicator (fun E => RadialShell.weight 2 (1+r) x E / (9*x^4)) := by
  funext E
  by_cases a : x < E
  · rw [indicator_of_mem (mem_Ioi.mpr a)]
    simp only [integrand,density,ite_eq_left a,coefficient,Nat.mul_zero,pow_zero,one_mul,scalarWeight,
      damp,MassProfile.shell,RadialShell.weight,
      RadialShell.momentum,neg_add,add_mul,exp_add,neg_one_mul]
    have u : (E^2-x^2)^2 = (√(E^2-x^2))^4 := by
      rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt
        (sub_nonneg.mpr (pow_le_pow_left₀ q a.le 2))]
    rw [ENNReal.toReal_ofReal (by positivity),u]
    ring
  rw [indicator_of_notMem (show E ∉ Ioi x from a)]
  simp [integrand,density,a]

theorem sliced_damp (r : ℝ) (q : 0 ≤ x) :
    (∫ E, integrand (damp r) (x,E)) = RadialShell.kernel 2 (1+r) x / (9*x^4) := by
  rw [integrand_damp r q,integral_indicator measurableSet_Ioi,integral_div]
  rfl

theorem scalar_reading [SFinite μ] (p : MassUV.Law F μ) (h : Integrable (damp r) (scalar μ)) :
    Integrable (fun x => RadialShell.kernel 2 (1+r) x / (9*x^4)) μ ∧
    (∫ y, damp r y ∂scalar μ) = ∫ x, RadialShell.kernel 2 (1+r) x / (9*x^4) ∂μ := by
  have e := (MassLaplace.supported.mp p.support).mono fun _ q => sliced_damp r q
  exact ⟨(integrand_finite h).integral_prod_left.congr e,
    (split_scalar h).trans (integral_congr_ae e)⟩

end
end Theory.JointShell
