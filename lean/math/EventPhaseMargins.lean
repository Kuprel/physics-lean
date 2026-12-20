import math.EventPhaseNoise

/-!
# Quantitative margins for the fourth-gap test

Bound the derivative of log ratio with respect to phase from
below across the relevant interval. A uniform margin then covers
all independent errors with absolute log size at most 0.0003.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey
noncomputable section
open Real Set Orbital Optics JacobiEvolution.Coupled

private theorem log_gap {x y : ℝ} (u : π/3 ≤ x) (v : y ≤ π/2)
    (z : x+0.0005 ≤ y) : logAt x+0.0012 < logAt y := by
  have l : x < y := by linarith only [z]
  have der (t : ℝ) : HasDerivAt logAt (2*π*sin t) t := by
    apply ((((hasDerivAt_cos t).const_mul 2).const_add 1).const_mul (-π)).congr_deriv
    ring
  obtain ⟨t,b,h⟩ := exists_hasDerivAt_eq_slope logAt (fun r => 2*π*sin r) l
    (fun _ _ => (der _).continuousAt.continuousWithinAt) (fun _ _ => der _)
  have q := sin_le_sin_of_le_of_le_pi_div_two (show -(π/2) ≤ π/6 by linarith only [pi_pos])
    (b.2.le.trans v) (show π/6 ≤ t by linarith only [b.1,u,pi_pos])
  rw [sin_pi_div_six] at q
  have c : 3 < 2*π*sin t := by linarith only [mul_le_mul_of_nonneg_left q pi_pos.le,pi_gt_three]
  rw [h,lt_div_iff₀ (sub_pos.mpr l)] at c
  linarith only [c,z]

variable {G : Exterior} {U : Factor G} {F : Flash G} {p : Pairs}

theorem margins (e : Clocks.Target U F) (s : 6 ≤ F.s) (h : Recorded p U F 0) :
    logAt (π/3)+0.0012 < logAt (turn p 0) ∧
    logAt 1.499+0.0012 < logAt (turn p 3) ∧
    logAt (turn p 3)+0.0012 < logAt (0.481*π) := by
  obtain ⟨l,u⟩ := e.relative_speed
  have c : deficit p 1 < 28/15 := (h.under 1).trans_le (by
    rw [h.measured]; exact e.budget s)
  rw [h.partial_eq,Nat.cast_one,mul_sub,mul_one,mul_left_comm (2*π),turns,
    Finset.sum_range_one,mul_div_cancel₀ _ (by positivity : 2*π ≠ 0)] at c
  have y := (fast_activated e s h).2
  have a : (180/7:ℝ)*F.width ≤ ((3:ℕ):ℝ) := by
    rw [Flash.width,e.receiver]
    push_cast
    linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<6) s]
  have b : 18.849*F.width ≤ 7/60*lap 0 3 := by
    rw [lap]
    push_cast at a ⊢
    linarith only [a,pi_gt_d4]
  have k := (e.phase (C:=U.counter F) rfl le_rfl b).2
  change -F.ω + 2*π/(U.counter F).interval (lap 0 3) < 3.19*F.ω at k
  rw [← Receiver.gap_eq] at k
  have j : 1.499+0.0005 ≤ turn p 3 := by
    have r := (U.counter F).interval_pos (lap_nonneg (d:=0) le_rfl 3)
    rw [← Receiver.gap_eq] at r
    have w : 2*π/(U.counter F).gap 0 3 < 4.19*F.ω := by linarith only [k]
    rw [div_lt_iff₀ r] at w
    rw [(h.reads 3).1]
    linarith only [w,pi_gt_d4]
  have g : turn p 3 + 0.0005 ≤ 0.481*π := by
    linarith only [h.below 3,mul_lt_mul_of_pos_right l (h.phase_pos 3),pi_gt_d4]
  exact ⟨log_gap le_rfl (by linarith only [h.growth (by decide : 0 < (3:ℕ)),y.2,pi_pos])
      (by linarith only [c,mul_lt_mul_of_pos_right u (h.phase_pos 0),pi_gt_d4]),
    log_gap (by linarith only [pi_lt_d4]) (by linarith only [g,pi_pos]) j,
    log_gap (by linarith only [y.1,pi_lt_d4]) (by linarith only [pi_pos]) g⟩

end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey
