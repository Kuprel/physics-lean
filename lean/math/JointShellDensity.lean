import math.JointShellEnergy
import math.RadialShellMoments

/-!
# Density in mass and energy for a smoothed trace

At each fixed mass, energy has the exact square-root threshold factor.
Integration over energy returns the mass kernel. The density includes
both the smoothing and any extra even power of mass.
-/
namespace Theory.JointShell
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory Real
open scoped InnerProductSpace Classical

variable {Q R : Measure (ℝ × ℝ)} {n : ℕ} {A B : Set ℝ} {t L : ℝ}

open MassProfile
variable {μ : Measure ℝ} {F : ℝ → ℝ} {m : ℝ}

def density (n : ℕ) (t : ℝ) (y : ℝ × ℝ) :=
  if y.1 < y.2 then coefficient n y * shell t y.1 y.2 else 0

theorem density_meas (n : ℕ) (t : ℝ) : Measurable (density n t) := by
  unfold density shell coefficient
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
    (by fun_prop) measurable_const

theorem density_nonneg (n : ℕ) (t : ℝ) (y : ℝ × ℝ) : 0 ≤ density n t y := by
  unfold density
  split
  · exact mul_nonneg (coefficient_pos _ _) (mul_nonneg (sqrt_nonneg _) (exp_pos _).le)
  exact le_rfl

theorem slice (n : ℕ) (t m : ℝ) :
    (fun E => density n t (m,E)) = (Ioi m).indicator (fun E => m^(2*n) * shell t m E) := by
  funext E
  simp only [density,coefficient,indicator,mem_Ioi]

theorem slice_integral (n : ℕ) (t m : ℝ) :
    ∫ E, density n t (m,E) = m^(2*n) * kernel t m := by
  rw [slice,integral_indicator measurableSet_Ioi,integral_const_mul,kernel]

theorem slice_finite (n : ℕ) (a : 0 < t) (p : 0 ≤ m) :
    Integrable (fun E => density n t (m,E)) := by
  rw [slice,integrable_indicator_iff measurableSet_Ioi]
  exact (MassUV.at_positive_time p a).const_mul _

theorem density_finite (d : MassUV.Law F μ) (n : ℕ) (a : 0 < t) :
    Integrable (density n t) (μ.prod (volume : Measure ℝ)) := by
  apply (integrable_prod_iff (density_meas n t).aestronglyMeasurable).mpr
  constructor
  · exact (MassLaplace.supported.mp d.support).mono fun _ p => slice_finite _ a p
  simp only [Real.norm_of_nonneg (density_nonneg _ _ _),slice_integral]
  simpa only [RadialShell.zero_kernel] using RadialShell.moment_finite d (2*n) 0 a

def shells (μ : Measure ℝ) :=
  (μ.prod (volume : Measure ℝ)).withDensity fun y => ENNReal.ofReal (density 0 1 y)

theorem shells_supported (d : MassUV.Law F μ) : Supported (shells μ) := by
  constructor
  · constructor
    rw [shells,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (density_finite d 0 zero_lt_one)
        (ae_of_all _ (density_nonneg _ _))]
    exact ENNReal.ofReal_lt_top
  apply (ae_withDensity_iff (density_meas 0 1).ennreal_ofReal).mpr
  have v : ∀ᵐ y ∂μ.prod (volume : Measure ℝ), 0 ≤ y.1 :=
    Measure.quasiMeasurePreserving_fst.ae (MassLaplace.supported.mp d.support)
  filter_upwards [v] with y h
  intro b
  refine ⟨h,le_of_not_gt fun e => b ?_⟩
  rw [density,ite_eq_right e.not_gt,ENNReal.ofReal_zero]

end
end Theory.JointShell
