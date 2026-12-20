import math.PolarDisk
import math.DiskMean

/-!
# Area coordinates on a displaced disk

Integrals are taken in the ordinary complex plane. Scaling by the
radius and translating the center reduce them to unit disk averages.
-/
namespace Theory.Droplet.Flux
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric
open Real (pi)

def disk (c : ℂ) (R : ℝ) : ℂ → ℝ := (ball c R).indicator 1

variable {E : Type} [NormedAddCommGroup E]

theorem integrable_ball {f : ℂ → E} (hf : Continuous f) (c : ℂ) (R : ℝ) :
    IntegrableOn f (ball c R) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall c R)).mono_set
    ball_subset_closedBall

theorem disk_integrable (c : ℂ) (R : ℝ) : Integrable (disk c R) :=
  (integrable_ball (continuous_const (y := (1:ℝ))) c R).integrable_indicator measurableSet_ball

variable [NormedSpace ℝ E]

theorem times (c : ℂ) (R : ℝ) (f : ℂ → E) (z : ℂ) :
    disk c R z • f z = (ball c R).indicator f z := by
  by_cases h : z ∈ ball c R <;> simp [disk,h]

theorem integrable_disk {f : ℂ → E} (hf : Continuous f) (c : ℂ) (R : ℝ) :
    Integrable (fun z => disk c R z • f z) := by
  simp only [times]
  exact (integrable_ball hf _ _).integrable_indicator measurableSet_ball

theorem disk_change (f : ℂ → E) (c : ℂ) {R : ℝ} (h : 0 < R) :
    (∫ z, disk c R z • f z) =
      R^2 • ∫ z : ℂ in ball 0 1, f (R • z + c) := by
  let g (z : ℂ) := disk c R z • f z
  have a := Measure.integral_comp_smul_of_nonneg (volume : Measure ℂ)
    (fun z => g (z+c)) R (hR := h.le)
  rw [Complex.finrank_real_complex,integral_add_right_eq_self] at a
  have e (z : ℂ) : g (R • z + c) =
      (ball (0:ℂ) 1).indicator (fun w => f (R • w + c)) z := by
    have t : R • z + c ∈ ball c R ↔ z ∈ ball (0:ℂ) 1 := by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos h,
        mem_ball,dist_zero_right,mul_lt_iff_lt_one_right h]
    by_cases p : z ∈ ball (0:ℂ) 1
    · rw [Set.indicator_of_mem p]; exact (times c R f _).trans (Set.indicator_of_mem (t.mpr p) _)
    rw [Set.indicator_of_notMem p]
    exact (times c R f _).trans (Set.indicator_of_notMem (mt t.mp p) _)
  simp_rw [e] at a
  rw [integral_indicator measurableSet_ball] at a
  rw [a,smul_inv_smul₀ (by positivity : R^2 ≠ 0)]

theorem area (c : ℂ) {R : ℝ} (h : 0 ≤ R) :
    (∫ z, disk c R z) = pi * R^2 := by
  rw [disk,integral_indicator_one measurableSet_ball,Measure.real,Complex.volume_ball,
    ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal h,ENNReal.coe_toReal,
    NNReal.coe_real_pi,mul_comm]

theorem full [CompleteSpace E] (x : E) : (∫ _ : ℂ in ball 0 1, x) = pi • x := by
  rw [setIntegral_const]
  simp [Measure.real]

theorem polar_zero (r : ℕ) (g : ℝ → ℝ) :
    (∫ z : ℂ in ball 0 1, g ‖z‖ • z^(r+1)) = 0 :=
  radial_zero g (f := fun z => z^(r+1)) (by fun_prop) (by simp)

theorem center_zero : (∫ z : ℂ in ball 0 1, z) = 0 := by
  simpa using polar_zero 0 (fun _ => 1)

theorem radial_mass : (∫ z : ℂ in ball 0 1, ‖z‖^2) = pi / 2 := by
  have e (u : ℝ) (_ : 0 ≤ u) : HasDerivAt (fun t => t^2/2) u u := by
    apply (((hasDerivAt_id' u).pow 2).div_const 2).congr_deriv
    ring
  simpa [div_eq_mul_inv] using disk_integral (f := fun t => t) continuous_id e (by norm_num : (0:ℝ) ≤ 1)

end
end Theory.Droplet.Flux
