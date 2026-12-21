import math.EnergyConvolution
import math.BernsteinFlow

/-!
# Radial Gaussian tests

A continuous radial positive kernel gives a nonnegative Gaussian
integral. Polar coordinates in three dimensions put the factor r²
in the integration measure.
-/
namespace Theory.RadialEnergy
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open Real WilsonForms WilsonForms.Combo
def weight (a r : ℝ) := r^2 * exp (-a*r^2)
def probe (a : ℝ) (F : ℝ → ℝ) := ∫ r in Ioi (0:ℝ), weight a r * F r

def spatial (F : ℝ → ℝ) (x y : Stage) := F ‖y-x‖

variable {a : ℝ} {F : ℝ → ℝ}

theorem spatial_bound (p : ∀ v, 0 ≤ pair (spatial F) v v) (x : Stage) :
    |F ‖x‖| ≤ F 0 := by
  have s (u v : Stage) : spatial F u v = spatial F v u := by
    rw [spatial,spatial,norm_sub_rev]
  have k := pair_bound _ s p (atom 0) (atom x)
  have b := p (atom 0)
  simp only [atom_pair,spatial,sub_self,sub_zero,norm_zero] at k b
  apply (sq_le_sq₀ (abs_nonneg _) b).mp
  rwa [sq_abs,sq (F 0)]

theorem probe_finite (h : 0 < a) (c : Continuous F)
    (p : ∀ v, 0 ≤ pair (spatial F) v v) :
    IntegrableOn (fun r => weight a r*F r) (Ioi 0) := by
  have b := gaussian_product h (c.measurable.comp measurable_norm) (spatial_bound p)
  have v := (integrable_fun_norm_addHaar (volume : Measure Stage)
    (f:=fun u : ℝ => exp (-a*u^2)*F u)).mp b
  simpa [Stage,weight,mul_assoc] using v

theorem probe_pos (h : 0 < a) (c : Continuous F)
    (p : ∀ v, 0 ≤ pair (spatial F) v v) : 0 ≤ probe a F := by
  have b := gaussian_nonneg h (c.measurable.comp measurable_norm) (spatial_bound p)
    (fun x => by simp) p
  have v := integral_fun_norm_addHaar (volume : Measure Stage) (fun u : ℝ => exp (-a*u^2)*F u)
  have u : 0 < (volume : Measure Stage).real (Metric.ball 0 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne
  rw [nsmul_eq_mul,smul_eq_mul] at v
  have q := b.trans_eq v
  have z : 0 < (Module.finrank ℝ Stage:ℝ) := by simp [Stage]
  have j := nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right q z) u
  simpa [probe,Stage,weight,mul_assoc] using j

end
end Theory.RadialEnergy
