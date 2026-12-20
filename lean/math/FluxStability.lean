import math.FluxPuncture
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Stability as the hole position changes with the flux

The outer shift varies by at most s times the displacement.
This factor cancels division by s in the measured moment.
-/
namespace Theory.Droplet.Flux
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric

variable {f : ℂ → ℂ} {p w : ℂ} {s : ℝ}

theorem outer_bounds (h : s ∈ Set.Ioc (0:ℝ) 1) : 1 ≤ outer s ∧ outer s ≤ 2 := by
  have p := outer_pos h.1.le
  have a := outer_sq h.1.le
  constructor <;> nlinarith [h.1,h.2]

theorem shift_coeff (h : s ∈ Set.Ioc (0:ℝ) 1) :
    0 ≤ s / outer s ∧ s / outer s ≤ s :=
  ⟨div_nonneg h.1.le (outer_pos h.1.le).le,
    div_le_self h.1.le (outer_bounds h).1⟩

def localDisk := closedBall (0:ℂ) 4

theorem path_mem (hp : ‖p‖ ≤ 1) (h : s ∈ Set.Ioc (0:ℝ) 1)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : path p s z ∈ localDisk := by
  rw [localDisk,mem_closedBall,dist_zero_right]
  rw [mem_ball,dist_zero_right] at hz
  apply (norm_add_le _ _).trans
  rw [shift,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (outer_pos h.1.le),abs_of_nonneg (shift_coeff h).1]
  nlinarith [(outer_bounds h).2,h.2,(shift_coeff h).2,
    mul_le_of_le_one_right (outer_pos h.1.le).le hz.le,
    mul_le_of_le_one_right (shift_coeff h).1 hp]

def inside (p : ℂ) (s : ℝ) (z : ℂ) := Real.sqrt s • z + spot s p

theorem inside_mem (hp : ‖p‖ ≤ 1) (h : s ∈ Set.Ioc (0:ℝ) 1)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : inside p s z ∈ localDisk := by
  rw [localDisk,mem_closedBall,dist_zero_right]
  rw [mem_ball,dist_zero_right] at hz
  apply (norm_add_le _ _).trans
  rw [spot,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (outer_pos h.1.le),abs_of_nonneg (Real.sqrt_nonneg _)]
  have a := Real.sqrt_le_sqrt h.2
  rw [Real.sqrt_one] at a
  linarith [(outer_bounds h).2,mul_le_of_le_one_right (Real.sqrt_nonneg s) hz.le,
    mul_le_of_le_one_right (outer_pos h.1.le).le hp]

theorem disk_bound (hc : ContDiff ℝ 1 f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ localDisk, ∀ v ∈ localDisk, ‖f u-f v‖ ≤ C*‖u-v‖ := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) 4).exists_bound_of_continuousOn
    (hc.continuous_fderiv (by simp)).continuousOn
  refine ⟨C,(norm_nonneg _).trans (hC 0 (by simp)),fun u hu v hv => ?_⟩
  exact (convex_closedBall (0:ℂ) 4).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hc.differentiable (by simp) x) hC hv hu

theorem average_bound {g t : ℂ → ℂ} (hg : Continuous g) (ht : Continuous t) {L : ℝ}
    (b : ∀ z ∈ ball (0:ℂ) 1, ‖g z-t z‖ ≤ L) :
    ‖(∫ z : ℂ in ball 0 1, g z) - ∫ z : ℂ in ball 0 1, t z‖ ≤ L * Real.pi := by
  rw [← integral_sub (integrable_ball hg _ _) (integrable_ball ht _ _)]
  have e : volume.real (ball (0:ℂ) 1) = Real.pi := by simp [Measure.real]
  rw [← e]
  exact norm_setIntegral_le_of_norm_le_const measure_ball_lt_top b

theorem move_bound (hc : ContDiff ℝ 1 f) :
    ∃ C : ℝ, ∀ p w s, ‖p‖ ≤ 1 → ‖w‖ ≤ 1 → s ∈ Set.Ioc (0:ℝ) 1 →
      ‖unitMoment f p s - unitMoment f w s‖ ≤ C * ‖p-w‖ := by
  obtain ⟨C,hC,b⟩ := disk_bound hc
  refine ⟨4*C,fun p w s hp hw h => ?_⟩
  have x : ‖moving f p s - moving f w s‖ ≤ (C * (s*‖p-w‖)) * Real.pi := by
    apply average_bound (hc.continuous.comp (path_cont p s))
      (hc.continuous.comp (path_cont w s))
    intro z hz
    apply (b _ (path_mem hp h hz) _ (path_mem hw h hz)).trans
    apply mul_le_mul_of_nonneg_left _ hC
    rw [path,path,add_sub_add_left_eq_sub,shift,shift,← smul_sub,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (shift_coeff h).1]
    exact mul_le_mul_of_nonneg_right (shift_coeff h).2 (norm_nonneg _)
  have y : ‖missing f p s - missing f w s‖ ≤ (C * (2*‖p-w‖)) * Real.pi := by
    have i (p : ℂ) : Continuous (inside p s) := by unfold inside; fun_prop
    apply average_bound (hc.continuous.comp (i p)) (hc.continuous.comp (i w))
    intro z hz
    apply (b _ (inside_mem hp h hz) _ (inside_mem hw h hz)).trans
    apply mul_le_mul_of_nonneg_left _ hC
    rw [inside,inside,add_sub_add_left_eq_sub,spot,spot,← smul_sub,norm_smul,
      Real.norm_eq_abs,abs_of_pos (outer_pos h.1.le)]
    exact mul_le_mul_of_nonneg_right (outer_bounds h).2 (norm_nonneg _)
  have hs := h.1
  have c : 0 < Real.pi := Real.pi_pos
  rw [split_hole hc.continuous p hs,split_hole hc.continuous w hs,← smul_sub,
    sub_sub_sub_comm,← smul_sub,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity))
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity),
    abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left x (by positivity)) (by positivity)) y) (by positivity)).trans ?_
  calc
    _ = (3+s) * C * ‖p-w‖ := by field_simp; ring
    _ ≤ _ := by gcongr; linarith [h.2]

end
end Theory.Droplet.Flux
