import math.AbelDimension

/-!
# Finiteness of the remaining integral

Compare the weighted rows at t and 2t. The average at t is at
most twice the average of the difference, which has an integrable
majorant independent of the length of the row.
-/
namespace Theory.RadialTrace
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open LaplaceTests

variable {F : ℝ → ℝ} {t R : ℝ}

theorem window_scale (R a : ℝ) (f : ℝ → ℝ) :
    window R (fun x => a * f x) = a * window R f := by
  unfold window
  rw [← intervalIntegral.integral_const_mul]
  simp only [mul_left_comm a]

theorem window_bound (p : 0 < R) (c : Continuous F) (v : ∀ x, 0 ≤ F x) (i : Integrable F) :
    window R F ≤ ∫ x in Ioi (0:ℝ), F x := by
  have d : Continuous (fun y => (1-y/R)*F y) := by fun_prop
  refine le_trans (b := ∫ x in (0:ℝ)..R, F x) ?_ ?_
  · exact intervalIntegral.integral_mono_on p.le (d.intervalIntegrable _ _)
      (c.intervalIntegrable _ _) fun x h =>
        mul_le_of_le_one_left (v x) (sub_le_self _ (div_nonneg h.1 p.le))
  rw [intervalIntegral.integral_of_le p.le]
  exact setIntegral_mono_set i.integrableOn (ae_of_all _ v)
    (Eventually.of_forall fun _ h => h.1)

variable (c : Profile F) (b : triples F)
include c b

theorem triples.half (p : 0 < t) (u : 0 < R) :
    2 * window R (fun y => F (radius (2*t) y)) ≤ window R (fun y => F (radius t y)) := by
  have q : 0 < 2*t := by positivity
  have h := Positive.antitone ((triples.spatial c b).window
    (fun _ l => continuous_const.mul (c.slice l)) u) p q (by linarith)
  rw [window_scale,window_scale,mul_assoc,mul_left_comm (2:ℝ) t] at h
  exact le_of_mul_le_mul_left h p

theorem triples.finite (p : 0 < t) : Integrable (fun y => F (radius t y)) := by
  have q : 0 < 2*t := by positivity
  have a : t ≤ 2*t := by linarith
  apply integrable_even (fun y => by rw [even])
  apply finite_of_windows (c.slice p) (fun x => c.nonneg _ (positive p x))
    (C := 2 * ∫ x in Ioi (0:ℝ), diff F t (2*t) x)
  intro R u
  have h := window_bound u (c.drop_cont p q) (c.drop_pos p a) (c.integrable_diff p a)
  have k (r : ℝ) (v : 0 < r) :
      Continuous (fun y => (1-y/R)*F (radius r y)) :=
    (continuous_const.sub (continuous_id.div_const R)).mul (c.slice v)
  have w := triples.half c b p u
  unfold window diff at *
  simp_rw [mul_sub] at h
  rw [intervalIntegral.integral_sub ((k t p).intervalIntegrable _ _)
    ((k (2*t) q).intervalIntegrable _ _)] at h
  linarith only [h,w]

end
end Theory.RadialTrace
