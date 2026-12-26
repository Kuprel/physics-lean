import Mathlib
import math.Irreducible

/-!
# Finite local averages for a confined wave function

If the average over a ball vanishes, the pointwise mass near its centre
is controlled by squared translation differences. Integrating in the
translation variable permits a single bound independent of how many
overlapping balls are needed to cover a bounded region.
-/
namespace Theory.LocalAverages
open MeasureTheory Real Set Metric Filter
open scoped InnerProductSpace
noncomputable section

abbrev X := EuclideanSpace ℝ (Fin 3)
abbrev Wave := Lp ℂ 2 (volume : Measure X)

theorem square (f : Wave) : Integrable (fun x => ‖f x‖^2) :=
  MemLp.integrable_norm_pow (p := 2) (by simpa using Lp.memLp f) (by decide)

theorem mass (f : Wave) : (∫ x, ‖f x‖^2) = ‖f‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using (L2.inner_def (𝕜 := ℝ) f f).symm

theorem local_int (f : Wave) (a : X) (r : ℝ) : IntegrableOn (fun x => f x) (ball a r) := by
  refine Integrable.mono' ((integrableOn_const (C := (1:ℝ))
    measure_ball_lt_top.ne).add (square f).integrableOn) ((Lp.stronglyMeasurable f).aestronglyMeasurable) ?_
  filter_upwards with x
  change ‖f x‖ ≤ 1 + ‖f x‖ ^ 2
  nlinarith [sq_nonneg (‖f x‖ - 1)]

theorem shifted (f : Wave) (x a : X) (r : ℝ) :
    IntegrableOn (fun y => ‖f x - f y‖^2) (ball a r) := by
  have ht := (local_int f a r).const_inner (𝕜 := ℝ) (f x)
  have hc : IntegrableOn (fun _ => ‖f x‖^2) (ball a r) :=
    integrableOn_const measure_ball_lt_top.ne
  simp_rw [norm_sub_sq_real]
  exact (hc.sub (ht.const_mul 2)).add (square f).integrableOn

theorem compare (f : Wave) {x a : X} {r : ℝ} (hx : x ∈ ball a r)
    (hz : (∫ y in ball a r, f y) = 0) :
    volume.real (ball (0:X) r) * ‖f x‖^2 ≤ ∫ h in ball (0:X) (2*r), ‖f x - f (x+h)‖^2 := by
  let g := fun y : X => ‖f x - f y‖^2
  have sub : ball a r ⊆ ball x (2*r) := by
    intro y hy
    rw [mem_ball] at hx hy ⊢
    linarith [dist_triangle y a x,dist_comm a x]
  have move : (∫ h in ball (0:X) (2*r), g (x+h)) = ∫ y in ball x (2*r), g y := by
    rw [← integral_indicator measurableSet_ball,← integral_indicator measurableSet_ball,
      ← integral_add_left_eq_self ((ball x (2*r)).indicator g) x]
    apply integral_congr_ae
    filter_upwards with h
    simp [Set.indicator,mem_ball,dist_eq_norm]
  have hle : (∫ y in ball a r, g y) ≤ ∫ h in ball (0:X) (2*r), ‖f x - f (x+h)‖^2 :=
    (setIntegral_mono_set (s := ball a r) (shifted f x x (2*r))
    (Eventually.of_forall fun y => sq_nonneg _) (Eventually.of_forall sub)).trans_eq move.symm
  refine le_trans ?_ hle
  unfold g
  have ht := (local_int f a r).const_inner (𝕜 := ℝ) (f x)
  have hc : IntegrableOn (fun _ => ‖f x‖^2) (ball a r) :=
    integrableOn_const measure_ball_lt_top.ne
  simp_rw [norm_sub_sq_real]
  rw [integral_add (hc.fun_sub (ht.const_mul 2)) (square f).integrableOn,
    integral_sub hc (ht.const_mul 2),integral_const_mul,integral_inner (local_int f a r),
    hz,inner_zero_right,mul_zero,sub_zero,setIntegral_const,smul_eq_mul,
    show volume.real (ball a r) = volume.real (ball (0:X) r) by
      simp only [Measure.real,Measure.addHaar_ball_center volume a]]
  exact le_add_of_nonneg_right (integral_nonneg fun y => sq_nonneg _)

theorem volume_ratio {r : ℝ} (hr : 0 < r) :
    volume.real (ball (0:X) (2*r)) = 8 * volume.real (ball (0:X) r) := by
  simp only [Measure.real,Measure.addHaar_ball volume (0:X) (mul_pos two_pos hr).le,
    Measure.addHaar_ball volume (0:X) hr.le,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (2*r)^Module.finrank ℝ X),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ r^Module.finrank ℝ X)]
  rw [show Module.finrank ℝ X = 3 by simp [X]]
  ring

end
end Theory.LocalAverages
