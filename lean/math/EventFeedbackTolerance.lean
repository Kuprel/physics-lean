import math.EventFeedbackReadout

/-!
# The feedback forecast at finite precision

A measured return probability is a frequency, so every input carries an
error. The forecasts of the readout module depend continuously on their
inputs whenever the first light time is positive. Inputs close enough to
three readings therefore place the held-out return close to their
forecast. One tolerance serves every coupled history and every coupling.

In the example with an unknown coupling, inputs within `1/1000` of their
nominal values place the fourth return within `7/625` of `601/625`. The
fixed-background forecast from the same light return is at most
`578/625`, so the two forecasts stay apart.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set Filter Topology

theorem continuous_fringe (p : ℝ) : Continuous (fringe p) :=
  continuous_const.sub (continuous_const.mul (continuous_const.sub continuous_cos))

theorem continuous_unfringe (p : ℝ) : Continuous (unfringe p) :=
  continuous_arccos.comp (by fun_prop)

theorem World.continuous_proper (W : World) : Continuous W.proper := by
  show Continuous fun x : ℝ => x + W.h*x^2/2 + W.κ*W.F.A*x^3/36
  fun_prop

namespace Fluid
variable (F : Fluid)

theorem continuous_time : Continuous fun w : ℝ × ℝ => F.time w.1 w.2 := by
  unfold time
  fun_prop

theorem continuousAt_rate {x τ : ℝ} (x₀ : 0 < x) :
    ContinuousAt (fun w : ℝ × ℝ => F.rate w.1 w.2) (x,τ) := by
  have a := F.dust
  have b := F.radiation
  unfold rate
  refine ContinuousAt.div₀ (by fun_prop) (by fun_prop) ?_
  show x^2/2 + √(x^4/4 + F.A*x^3*(τ-x)/(3*(F.A+F.B))) ≠ 0
  positivity

end Fluid

namespace Pair
variable (P : Pair)

theorem continuous_lightTime : Continuous P.lightTime :=
  (continuous_unfringe _).div_const _

theorem continuous_matterTime : Continuous P.matterTime :=
  (continuous_unfringe _).div_const _

theorem continuous_forecast {κ : ℝ} (k : 0 < κ) : Continuous (P.forecast k) :=
  (continuous_fringe _).comp (continuous_const.mul
    ((P.world k).continuous_proper.comp P.continuous_lightTime))

/-- The forecast from three returns is continuous at any inputs whose first
light time is positive. -/
theorem continuousAt_predict {L M N : ℝ} (x : 0 < P.lightTime L) :
    ContinuousAt (fun w : ℝ × ℝ × ℝ => P.predict w.1 w.2.1 w.2.2) (L,M,N) := by
  have r : ContinuousAt (fun w : ℝ × ℝ × ℝ => P.expansion w.1 w.2.1) (L,M,N) :=
    ContinuousAt.comp₂ (f := fun w : ℝ × ℝ => P.source.rate w.1 w.2)
      (g := fun w : ℝ × ℝ × ℝ => P.lightTime w.1) (h := fun w : ℝ × ℝ × ℝ => P.matterTime w.2.1)
      (P.source.continuousAt_rate x) (P.continuous_lightTime.comp continuous_fst).continuousAt
      (P.continuous_matterTime.comp (continuous_fst.comp continuous_snd)).continuousAt
  have c : Continuous fun w : ℝ × ℝ => fringe P.matter.chance (P.m*P.source.time w.1 w.2) :=
    (continuous_fringe _).comp (continuous_const.mul P.source.continuous_time)
  exact ContinuousAt.comp₂ (f := fun w : ℝ × ℝ => fringe P.matter.chance (P.m*P.source.time w.1 w.2))
    (g := fun w : ℝ × ℝ × ℝ => P.expansion w.1 w.2.1) (h := fun w : ℝ × ℝ × ℝ => P.lightTime w.2.2)
    c.continuousAt r (P.continuous_lightTime.comp (continuous_snd.comp continuous_snd)).continuousAt

/-- Inputs close enough to three readings place the held-out matter return
within any chosen distance of their forecast. One tolerance serves every
coupled history and every coupling. -/
theorem stable {L M N δ : ℝ} (x : 0 < P.lightTime L) (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (T : Lovelock.Natural) (C : History) (f g : ℝ → Spin) (κ s t : ℝ),
      P.Coupled T C f g → 0 < κ → Calibrated T κ →
      s ∈ C.D → 0 < P.ν*C.η s → P.ν*C.η s ≤ π → P.m*C.τ s ≤ π →
      t ∈ C.D → 0 ≤ P.ν*C.η t → P.ν*C.η t ≤ π →
      |P.light.transition (g s) - L| < ε → |P.matter.transition (f s) - M| < ε →
      |P.light.transition (g t) - N| < ε →
      |P.matter.transition (f t) - P.predict L M N| < δ := by
  obtain ⟨ε,e,c⟩ := Metric.continuousAt_iff.mp (P.continuousAt_predict (M:=M) (N:=N) x) δ hδ
  refine ⟨ε,e,fun T C f g κ s t r k v us l₀ l₁ m₁ u b₀ b₁ a b d => ?_⟩
  rw [(r.forecasts k v us l₀ l₁ m₁ u b₀ b₁).1]
  have q := @c (P.light.transition (g s),P.matter.transition (f s),P.light.transition (g t))
    (by simp only [Prod.dist_eq,Real.dist_eq]; exact max_lt a (max_lt b d))
  simpa only [Real.dist_eq] using q

/-- With the coupling known, a light return close enough to a reading places
the matter return at that event within any chosen distance of its forecast. -/
theorem stable_known {κ N δ : ℝ} (k : 0 < κ) (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (T : Lovelock.Natural) (C : History) (f g : ℝ → Spin) (t : ℝ),
      P.Coupled T C f g → Calibrated T κ → t ∈ C.D → 0 ≤ P.ν*C.η t → P.ν*C.η t ≤ π →
      |P.light.transition (g t) - N| < ε →
      |P.matter.transition (f t) - P.forecast k N| < δ := by
  obtain ⟨ε,e,c⟩ := Metric.continuous_iff.mp (P.continuous_forecast k) N δ hδ
  refine ⟨ε,e,fun T C f g t r v u b₀ b₁ a => ?_⟩
  rw [r.predicts k v u b₀ b₁]
  have q := c (P.light.transition (g t)) (by rwa [Real.dist_eq])
  rwa [Real.dist_eq] at q

end Pair

/-! ## The example at finite precision -/

/-- On the first half cycle a phase lies between two others when its cosine does. -/
theorem phase_between {a b z : ℝ} (a₁ : a ≤ π) (b₀ : 0 ≤ b) (z₀ : 0 ≤ z) (z₁ : z ≤ π)
    (ha : cos z ≤ cos a) (hb : cos b ≤ cos z) : a ≤ z ∧ z ≤ b :=
  ⟨not_lt.mp fun h => absurd ha (not_le.mpr (cos_lt_cos_of_nonneg_of_le_pi z₀ a₁ h)),
    not_lt.mp fun h => absurd hb (not_le.mpr (cos_lt_cos_of_nonneg_of_le_pi b₀ z₁ h))⟩

/-- Moving the phase `π/3` by `π/1000` moves its cosine by more than `5/2016`. -/
theorem third_window : cos (π/3+π/1000) ≤ 1/2-5/2016 ∧ 1/2+5/2016 ≤ cos (π/3-π/1000) := by
  have p₀ := pi_gt_d2
  have p₁ := pi_lt_d2
  have u₀ : 0 < π/1000 := by positivity
  have s := sin_gt_sub_cube u₀
  have c₀ := cos_le_one (π/1000)
  have c₁ := one_sub_sq_div_two_le_cos (x := π/1000)
  have r : (1.732:ℝ) < √3 := by
    rw [lt_sqrt (by norm_num)]
    norm_num
  have q₃ : (π/1000)^3 < (3.15/1000)^3 := pow_lt_pow_left₀ (by linarith) u₀.le (by norm_num)
  have q₂ : (π/1000)^2 < (3.15/1000)^2 := pow_lt_pow_left₀ (by linarith) u₀.le (by norm_num)
  have l : (0.003139:ℝ) < sin (π/1000) := by linarith
  have k : 1.732*0.003139 < √3*sin (π/1000) := mul_lt_mul'' r l (by norm_num) (by norm_num)
  rw [cos_add,cos_sub,cos_pi_div_three,sin_pi_div_three]
  constructor <;> nlinarith

/-- Moving the phase `π/2` by `π/200` moves its cosine by more than `5/384`. -/
theorem quarter_window : 5/384 ≤ sin (π/200) := by
  have p₀ := pi_gt_d2
  have p₁ := pi_lt_d2
  have u₀ : 0 < π/200 := by positivity
  have s := sin_gt_sub_cube u₀
  have q : (π/200)^3 < (3.15/200)^3 := pow_lt_pow_left₀ (by linarith) u₀.le (by norm_num)
  linarith

/-- With light time and proper time scaled by `π` and known to the stated
windows, the scaled expansion rate lies between `4.87` and `5.13`. -/
theorem rate_window {X Y H : ℝ} (H₀ : 0 < H) (X₀ : 997/3000 ≤ X) (X₁ : X ≤ 1003/3000)
    (Y₀ : 33/50 ≤ Y) (Y₁ : Y ≤ 101/150) (e : Y = X + H*X^2/2 + 3*H^2*X^3/50) :
    487/100 ≤ H ∧ H ≤ 513/100 := by
  have X₂ : 0 < X := by linarith
  constructor
  · by_contra c
    have c' : H ≤ 487/100 := (not_le.mp c).le
    have a : X + H*X^2/2 + 3*H^2*X^3/50 ≤
        1003/3000 + 487/100*(1003/3000)^2/2 + 3*(487/100)^2*(1003/3000)^3/50 := by
      gcongr
    norm_num at a
    linarith
  · by_contra c
    have c' : 513/100 ≤ H := (not_le.mp c).le
    have a : 997/3000 + 513/100*(997/3000)^2/2 + 3*(513/100)^2*(997/3000)^3/50 ≤
        X + H*X^2/2 + 3*H^2*X^3/50 := by
      gcongr
    norm_num at a
    linarith

/-- The scaled matter phase at the second event stays within `221/5000` of `5/3`. -/
theorem phase_forecast {Z W H : ℝ} (H₀ : 487/100 ≤ H) (H₁ : H ≤ 513/100) (Z₀ : 1997/3000 ≤ Z)
    (Z₁ : Z ≤ 2003/3000) (e : W = Z + H*Z^2/2 + 3*H^2*Z^3/50) : |3/4*W - 5/3| ≤ 221/5000 := by
  have H₂ : 0 < H := by linarith
  have Z₂ : 0 < Z := by linarith
  have a : 1997/3000 + 487/100*(1997/3000)^2/2 + 3*(487/100)^2*(1997/3000)^3/50 ≤
      Z + H*Z^2/2 + 3*H^2*Z^3/50 := by
    gcongr
  have b : Z + H*Z^2/2 + 3*H^2*Z^3/50 ≤
      2003/3000 + 513/100*(2003/3000)^2/2 + 3*(513/100)^2*(2003/3000)^3/50 := by
    gcongr
  norm_num at a b
  rw [abs_le]
  constructor <;> linarith

/-- The scale at the second event lies between `6.1` and `6.6`. -/
theorem scale_window {Z H : ℝ} (H₀ : 487/100 ≤ H) (H₁ : H ≤ 513/100) (Z₀ : 1997/3000 ≤ Z)
    (Z₁ : Z ≤ 2003/3000) : 61/10 ≤ 1 + H*Z + 9/50*H^2*Z^2 ∧ 1 + H*Z + 9/50*H^2*Z^2 ≤ 33/5 := by
  have H₂ : 0 < H := by linarith
  have Z₂ : 0 < Z := by linarith
  have a : 1 + 487/100*(1997/3000) + 9/50*(487/100)^2*(1997/3000)^2 ≤
      1 + H*Z + 9/50*H^2*Z^2 := by
    gcongr
  have b : 1 + H*Z + 9/50*H^2*Z^2 ≤
      1 + 513/100*(2003/3000) + 9/50*(513/100)^2*(2003/3000)^2 := by
    gcongr
  norm_num at a b
  constructor <;> linarith

/-- Returns within `1/1000` of `499/625`, `577/625` and `247/625` confine the
light phase, the matter phase and the second light phase, each on its first
half cycle. -/
theorem probe_phases {x y z : ℝ} (x₀ : 0 ≤ x) (x₁ : x ≤ π) (y₀ : 0 ≤ y) (y₁ : y ≤ π)
    (z₀ : 0 ≤ z) (z₁ : z ≤ π) (L : |fringe (7/25) x - 499/625| ≤ 1/1000)
    (M : |fringe (24/25) y - 577/625| ≤ 1/1000) (N : |fringe (7/25) z - 247/625| ≤ 1/1000) :
    (π/3-π/1000 ≤ x ∧ x ≤ π/3+π/1000) ∧ (π/2-π/200 ≤ y ∧ y ≤ π/2+π/200) ∧
      (2*π/3-π/1000 ≤ z ∧ z ≤ 2*π/3+π/1000) := by
  have π₀ := pi_pos
  unfold fringe at L M N
  obtain ⟨L₀,L₁⟩ := abs_le.mp L
  obtain ⟨M₀,M₁⟩ := abs_le.mp M
  obtain ⟨N₀,N₁⟩ := abs_le.mp N
  obtain ⟨w₁,w₂⟩ := third_window
  have w₃ := quarter_window
  refine ⟨phase_between (by linarith) (by linarith) x₀ x₁ (by linarith) (by linarith),
    phase_between (by linarith) (by linarith) y₀ y₁ (by rw [cos_pi_div_two_sub]; linarith)
      (by rw [add_comm,cos_add_pi_div_two]; linarith),
    phase_between (by linarith) (by linarith) z₀ z₁
      (by rw [show 2*π/3-π/1000 = π-(π/3+π/1000) by ring,cos_pi_sub]; linarith)
      (by rw [show 2*π/3+π/1000 = π-(π/3-π/1000) by ring,cos_pi_sub]; linarith)⟩

/-- A scaled expansion rate between `4.87` and `5.13` puts `3 H^2` between `71` and `79`. -/
theorem coupling_window {H : ℝ} (H₀ : 487/100 ≤ H) (H₁ : H ≤ 513/100) :
    71 ≤ 3*H^2 ∧ 3*H^2 ≤ 79 := by
  constructor <;> nlinarith

/-- A matter phase within `221π/5000` of `5π/3` returns within `7/625` of `601/625`. -/
theorem probe_late {z : ℝ} (h : |z - 5*π/3| ≤ π*(221/5000)) :
    |fringe (24/25) z - 601/625| ≤ 7/625 := by
  have p₁ := pi_lt_d2
  have c₅ : cos (5*π/3) = 1/2 := by
    rw [show 5*π/3 = -(π/3)+2*π by ring,cos_add_two_pi,cos_neg,cos_pi_div_three]
  have d := (abs_cos_sub_cos_le z (5*π/3)).trans h
  rw [c₅] at d
  obtain ⟨d₀,d₁⟩ := abs_le.mp d
  unfold fringe
  rw [abs_le]
  constructor <;> linarith

/-- A matter phase within `3π/4000` of `π/2` returns with probability at most `578/625`. -/
theorem probe_flat {z : ℝ} (h : |z - π/2| ≤ 3*π/4000) : fringe (24/25) z ≤ 578/625 := by
  have p₁ := pi_lt_d2
  have d := (abs_cos_sub_cos_le z (π/2)).trans h
  rw [cos_pi_div_two,sub_zero] at d
  have c := (le_abs_self _).trans d
  unfold fringe
  linarith

/-- In every admissible history and for every coupling, returns within `1/1000`
of `499/625` and `577/625` at one event and of `247/625` at another place the
matter return at the second event within `7/625` of `601/625`. They confine the
coupling to `[71/π^2, 79/π^2]` and the scale there to `[6.1, 6.6]`. Holding
the scale at one would forecast at most `578/625` from the same light return. -/
theorem probe_tolerates {κ : ℝ} {T : Lovelock.Natural} {C : History} {f g : ℝ → Spin}
    {s t : ℝ} (k : 0 < κ) (v : Calibrated T κ) (r : probe.Coupled T C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π)
    (L : |probe.light.transition (g s) - 499/625| ≤ 1/1000)
    (M : |probe.matter.transition (f s) - 577/625| ≤ 1/1000)
    (N : |probe.light.transition (g t) - 247/625| ≤ 1/1000) :
    |probe.matter.transition (f t) - 601/625| ≤ 7/625 ∧
    71/π^2 ≤ κ ∧ κ ≤ 79/π^2 ∧ 61/10 ≤ C.a t ∧ C.a t ≤ 33/5 ∧
    fringe probe.matter.chance (probe.m*probe.lightTime (probe.light.transition (g t))) ≤
      578/625 := by
  have π₀ := pi_pos
  have F := r.field k v
  have ν₁ : probe.ν = 1 := rfl
  have m₃ : probe.m = 3/4 := rfl
  have e₅ : probe.lightTime (probe.light.transition (g t)) = C.η t :=
    (r.readout k v u (by rw [ν₁,one_mul]; exact b₀) (by rw [ν₁,one_mul]; exact b₁)).1
  rw [e₅,(r.toMotion.probabilities u).1,probe_values.1,m₃]
  rw [(r.toMotion.probabilities us).2,probe_values.2.1,ν₁,one_mul] at L
  rw [(r.toMotion.probabilities us).1,probe_values.1,m₃] at M
  rw [(r.toMotion.probabilities u).2,probe_values.2.1,ν₁,one_mul] at N
  have y₀ : C.η s < C.τ s := by
    rw [F.1.elapsed us]
    exact (probe.world k).longer l₀
  obtain ⟨xs,zs,xt⟩ := probe_phases l₀.le l₁ (by linarith) (by linarith) b₀ b₁ L M N
  have h₀ := (probe.world k).h_pos
  have es : C.τ s/π = C.η s/π + ((probe.world k).h*π)*(C.η s/π)^2/2 +
      3*((probe.world k).h*π)^2*(C.η s/π)^3/50 := by
    rw [F.1.elapsed us,probe.world_time k,Fluid.time,probe_source.1,probe_source.2]
    field_simp
    ring
  have et : C.τ t/π = C.η t/π + ((probe.world k).h*π)*(C.η t/π)^2/2 +
      3*((probe.world k).h*π)^2*(C.η t/π)^3/50 := by
    rw [F.1.elapsed u,probe.world_time k,Fluid.time,probe_source.1,probe_source.2]
    field_simp
    ring
  have hb := rate_window (by positivity)
    (by rw [le_div_iff₀ π₀]; linarith) (by rw [div_le_iff₀ π₀]; linarith)
    (by rw [le_div_iff₀ π₀]; linarith) (by rw [div_le_iff₀ π₀]; linarith) es
  have z₀ : 1997/3000 ≤ C.η t/π := by
    rw [le_div_iff₀ π₀]
    linarith
  have z₁ : C.η t/π ≤ 2003/3000 := by
    rw [div_le_iff₀ π₀]
    linarith
  have ft := phase_forecast hb.1 hb.2 z₀ z₁ et
  have c := (probe.world k).coupling
  change 3*(probe.world k).h^2/(probe.source.A+probe.source.B) = κ at c
  rw [probe_source.1,probe_source.2] at c
  have κh : κ*π^2 = 3*((probe.world k).h*π)^2 := by linear_combination (-π^2)*c
  have cw := coupling_window hb.1 hb.2
  have sc : C.a t = 1 + ((probe.world k).h*π)*(C.η t/π) +
      9/50*((probe.world k).h*π)^2*(C.η t/π)^2 := by
    rw [F.1.scale u,probe.world_scale k,Fluid.scale,probe_source.1,probe_source.2]
    field_simp
    ring
  have sw := scale_window hb.1 hb.2 z₀ z₁
  refine ⟨probe_late ?_,?_,?_,?_,?_,probe_flat ?_⟩
  · have q := mul_div_cancel₀ (C.τ t) π₀.ne'
    rw [show 3/4*C.τ t - 5*π/3 = π*(3/4*(C.τ t/π) - 5/3) by linear_combination (-3/4:ℝ)*q,
      abs_mul,abs_of_pos π₀]
    exact mul_le_mul_of_nonneg_left ft π₀.le
  · rw [div_le_iff₀ (by positivity),κh]
    exact cw.1
  · rw [le_div_iff₀ (by positivity),κh]
    exact cw.2
  · rw [sc]
    exact sw.1
  · rw [sc]
    exact sw.2
  rw [abs_le]
  constructor <;> linarith [xt.1,xt.2]

end
end Theory.EventGeometry.Feedback
