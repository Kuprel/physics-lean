import math.EventFeedbackLater
import physics.EventFeedbackMargin

/-!
# The vacuum term read at a later event

`probe_margin` fits the calibrated cubic at the first event and reads the
sign of `Λ` from the matter return at the second. A vacuum term acts more
strongly as the scale grows, so a later event reads it more finely. Fit the
cubic instead at the second event, where the light return is `247/625` and
the matter return `601/625`. Then read the matter return at a later event
where the light return is `499/625` on the second half cycle of the light
clock, at light time `5π/3`. The calibrated history again gives `601/625`
there, now at matter phase `35π/3`.

Under any natural response in flat space this return lies above `601/625`,
on it or below it as `Λ` is positive, zero or negative. With the three
inputs known to within `1/1000`, a return above `617/625` shows `Λ > 0` and
one below `580/625` shows `Λ < 0`. In a curved space the same returns show
`Λ > 0 ∨ k < 0` and `Λ < 0 ∨ k > 0`, and under the calibrated response they
give the sign of `k`. No barrier is needed. The proofs use only the
comparison of proper time with the cubic and interval arithmetic on the
cubic.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set

open Lovelock

/-- The calibrated cubic fitted at the second event, read to within `1/1000`.
With the half cycles stated and returns within `1/1000` of `247/625` and
`601/625` at `t` and of `499/625` at `w`, some positive rate `h` fits the
calibrated cubic to `t`. At `w` that cubic gives a matter phase between `11π`
and `12π` and a matter return between `580/625` and `617/625`. -/
theorem probe_later_fit {C : History} {f g : ℝ → Spin} {t w : ℝ} (r : probe.Motion C f g)
    (ut : t ∈ C.D) (a₀ : 0 ≤ C.η t) (a₁ : C.η t ≤ π) (n₀ : 4*π/3 ≤ C.τ t) (n₁ : C.τ t ≤ 8*π/3)
    (uw : w ∈ C.D) (c₀ : π ≤ C.η w) (c₁ : C.η w ≤ 2*π)
    (N : |probe.light.transition (g t) - 247/625| ≤ 1/1000)
    (O : |probe.matter.transition (f t) - 601/625| ≤ 1/1000)
    (Q : |probe.light.transition (g w) - 499/625| ≤ 1/1000) :
    ∃ h, 0 < h ∧ C.τ t = probe.source.time h (C.η t) ∧ 0 < C.η t ∧ C.η t < C.η w ∧
      11*π ≤ 3/4*probe.source.time h (C.η w) ∧ 3/4*probe.source.time h (C.η w) ≤ 12*π ∧
      580/625 ≤ fringe (24/25) (3/4*probe.source.time h (C.η w)) ∧
      fringe (24/25) (3/4*probe.source.time h (C.η w)) ≤ 617/625 := by
  have π₀ := pi_pos
  have ν₁ : probe.ν = 1 := rfl
  have m₃ : probe.m = 3/4 := rfl
  rw [(r.probabilities ut).2, probe_values.2.1, ν₁, one_mul] at N
  rw [(r.probabilities ut).1, probe_values.1, m₃] at O
  rw [(r.probabilities uw).2, probe_values.2.1, ν₁, one_mul] at Q
  obtain ⟨⟨xt₀, xt₁⟩, ⟨yt₀, yt₁⟩, ⟨zw₀, zw₁⟩⟩ :=
    later_phases a₀ a₁ (by linarith) (by linarith) c₀ c₁ N O Q
  have x₀ : 0 < C.η t := by linarith
  have tw : C.η t < C.η w := by linarith
  obtain ⟨h, hh, fit⟩ : ∃ h ∈ Icc (0:ℝ) 10, probe.source.time h (C.η t) = C.τ t := by
    have c : Continuous fun h => probe.source.time h (C.η t) := by
      unfold Fluid.time
      fun_prop
    have lower : probe.source.time 0 (C.η t) ≤ C.τ t := by
      rw [Fluid.time]
      norm_num
      linarith
    have upper : C.τ t ≤ probe.source.time 10 (C.η t) := by
      have e₁ : 2 ≤ C.η t := by linarith [pi_gt_d2]
      have q₂ : 4 ≤ C.η t^2 := by nlinarith
      have q₃ : 0 ≤ C.η t^3 := pow_nonneg x₀.le 3
      have p₁ := pi_lt_d2
      rw [Fluid.time, probe_source.1, probe_source.2]
      linarith
    obtain ⟨h, hh, e⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 10) c.continuousOn
      (⟨lower, upper⟩ : C.τ t ∈ Icc (probe.source.time 0 (C.η t)) (probe.source.time 10 (C.η t)))
    exact ⟨h, hh, e⟩
  have hpos : 0 < h := by
    rcases hh.1.eq_or_lt with h0 | h0
    · exfalso
      rw [← h0, Fluid.time] at fit
      norm_num at fit
      linarith
    · exact h0
  have et : C.τ t/π = C.η t/π + (h*π)*(C.η t/π)^2/2 + 3*(h*π)^2*(C.η t/π)^3/50 := by
    rw [← fit, Fluid.time, probe_source.1, probe_source.2]
    field_simp
    ring
  have ew : probe.source.time h (C.η w)/π =
      C.η w/π + (h*π)*(C.η w/π)^2/2 + 3*(h*π)^2*(C.η w/π)^3/50 := by
    rw [Fluid.time, probe_source.1, probe_source.2]
    field_simp
    ring
  have hb := later_rate (by positivity)
    (by rw [le_div_iff₀ π₀]; linarith) (by rw [div_le_iff₀ π₀]; linarith)
    (by rw [le_div_iff₀ π₀]; linarith) (by rw [div_le_iff₀ π₀]; linarith) et
  have z₀ : 4997/3000 ≤ C.η w/π := by
    rw [le_div_iff₀ π₀]
    linarith
  have z₁ : C.η w/π ≤ 5003/3000 := by
    rw [div_le_iff₀ π₀]
    linarith
  have ft := later_forecast hb.1 hb.2 z₀ z₁ ew
  have pw : |3/4*probe.source.time h (C.η w) - 35*π/3| ≤ π/7 := by
    have q := mul_div_cancel₀ (probe.source.time h (C.η w)) π₀.ne'
    rw [show 3/4*probe.source.time h (C.η w) - 35*π/3 =
        π*(3/4*(probe.source.time h (C.η w)/π) - 35/3) by linear_combination (-3/4:ℝ)*q,
      abs_mul, abs_of_pos π₀, show π/7 = π*(1/7) by ring]
    exact mul_le_mul_of_nonneg_left ft π₀.le
  obtain ⟨p₀, p₁⟩ := abs_le.mp pw
  obtain ⟨d₀, d₁⟩ := later_return pw
  exact ⟨h, hpos, fit.symm, x₀, tw, by linarith, by linarith, d₀, d₁⟩

/-- The vacuum term read at a later event. Under any natural response in flat
space, take a second event `t` with light return `247/625` on the first half
cycle of the light clock and matter return `601/625` on the second half cycle
of the matter clock, and a later event `w` with light return `499/625` on the
second half cycle of the light clock and matter phase between `11π` and
`12π`. The matter return at `w` exceeds `601/625`, equals it or falls below it
exactly as `Λ` is positive, zero or negative. -/
theorem probe_later_vacuum {T : Natural} {Λ κ : ℝ} {C : History} {f g : ℝ → Spin} {t w : ℝ}
    (e : T.Represents Λ κ) (r : probe.Coupled T C f g)
    (ut : t ∈ C.D) (a₀ : 0 ≤ C.η t) (a₁ : C.η t ≤ π) (n₀ : 4*π/3 ≤ C.τ t) (n₁ : C.τ t ≤ 8*π/3)
    (uw : w ∈ C.D) (c₀ : π ≤ C.η w) (c₁ : C.η w ≤ 2*π) (q₀ : 44*π/3 ≤ C.τ w)
    (q₁ : C.τ w ≤ 16*π)
    (N : probe.light.transition (g t) = 247/625) (O : probe.matter.transition (f t) = 601/625)
    (Q : probe.light.transition (g w) = 499/625) :
    (0 < Λ ↔ 601/625 < probe.matter.transition (f w)) ∧
    (Λ = 0 ↔ probe.matter.transition (f w) = 601/625) ∧
    (Λ < 0 ↔ probe.matter.transition (f w) < 601/625) := by
  have π₀ := pi_pos
  have ν₁ : probe.ν = 1 := rfl
  have m₃ : probe.m = 3/4 := rfl
  rw [(r.toMotion.probabilities ut).2, probe_values.2.1, ν₁, one_mul, fringe] at N
  rw [(r.toMotion.probabilities ut).1, probe_values.1, m₃, fringe] at O
  rw [(r.toMotion.probabilities uw).2, probe_values.2.1, ν₁, one_mul, fringe] at Q
  have ηt : C.η t = 2*π/3 := by
    have c : cos (C.η t) = cos (2*π/3) := by
      rw [show 2*π/3 = π - π/3 by ring, cos_pi_sub, cos_pi_div_three]
      linarith
    exact injOn_cos ⟨a₀, a₁⟩ ⟨by positivity, by linarith⟩ c
  have τt : C.τ t = 20*π/9 := by
    have c : cos (2*π - 3/4*C.τ t) = cos (π/3) := by
      rw [cos_two_pi_sub, cos_pi_div_three]
      linarith
    have := injOn_cos ⟨by linarith, by linarith⟩ ⟨by positivity, by linarith⟩ c
    linarith
  have ηw : C.η w = 5*π/3 := by
    have c : cos (2*π - C.η w) = cos (π/3) := by
      rw [cos_two_pi_sub, cos_pi_div_three]
      linarith
    have := injOn_cos ⟨by linarith, by linarith⟩ ⟨by positivity, by linarith⟩ c
    linarith
  have fit : C.τ t = probe.source.time (5/π) (C.η t) := by
    rw [τt, ηt, Fluid.time, probe_source.1, probe_source.2]
    field_simp
    ring
  have cw : probe.source.time (5/π) (C.η w) = 140*π/9 := by
    rw [ηw, Fluid.time, probe_source.1, probe_source.2]
    field_simp
    ring
  have c₅ : fringe (24/25) (35*π/3) = 601/625 := by
    rw [fringe, show 35*π/3 = -(π/3) + ((6:ℕ):ℝ)*(2*π) by push_cast; ring,
      cos_add_nat_mul_two_pi, cos_neg, cos_pi_div_three]
    norm_num
  have ret : probe.matter.transition (f w) = fringe (24/25) (3/4*C.τ w) := by
    rw [(r.toMotion.probabilities uw).1, probe_values.1, m₃]
  have V := r.vacuum e (h := 5/π) (by positivity) ut uw (by rw [ηt]; positivity)
    (by rw [ηt, ηw]; linarith) fit
  rw [cw] at V
  have pos : 0 < Λ → 601/625 < probe.matter.transition (f w) := by
    intro p
    have c := fringe_rises_late (by linarith) (by linarith)
      (by linarith [V.1 p] : 35*π/3 < 3/4*C.τ w)
    rw [ret, ← c₅]
    exact c
  have neg : Λ < 0 → probe.matter.transition (f w) < 601/625 := by
    intro p
    have c := fringe_rises_late (by linarith) (by linarith)
      (by linarith [V.2 p] : 3/4*C.τ w < 35*π/3)
    rw [ret, ← c₅]
    exact c
  have zero : Λ = 0 → probe.matter.transition (f w) = 601/625 := by
    intro z
    subst z
    have q := r.cubic e (by positivity : (0:ℝ) < 5/π) ut uw (by rw [ηt]; positivity) fit
    rw [ret, q, cw, show 3/4*(140*π/9) = 35*π/3 by ring, c₅]
  refine ⟨⟨pos,fun p => ?_⟩,⟨zero,fun p => ?_⟩,⟨neg,fun p => ?_⟩⟩
  · rcases lt_trichotomy Λ 0 with c | c | c
    · linarith [neg c]
    · linarith [zero c]
    · exact c
  · rcases lt_trichotomy Λ 0 with c | c | c
    · linarith [neg c]
    · exact c
    · linarith [pos c]
  · rcases lt_trichotomy Λ 0 with c | c | c
    · exact c
    · linarith [zero c]
    · linarith [pos c]

/-- The later reading at finite precision. Under any natural response in flat
space, with the half cycles of `probe_later_vacuum` and the three inputs within
`1/1000` of `247/625`, `601/625` and `499/625`, a matter return at `w` above
`617/625` gives `Λ > 0`, and one below `580/625` gives `Λ < 0`. -/
theorem probe_later_margin {T : Natural} {Λ κ : ℝ} {C : History} {f g : ℝ → Spin} {t w : ℝ}
    (e : T.Represents Λ κ) (r : probe.Coupled T C f g)
    (ut : t ∈ C.D) (a₀ : 0 ≤ C.η t) (a₁ : C.η t ≤ π) (n₀ : 4*π/3 ≤ C.τ t) (n₁ : C.τ t ≤ 8*π/3)
    (uw : w ∈ C.D) (c₀ : π ≤ C.η w) (c₁ : C.η w ≤ 2*π) (q₀ : 44*π/3 ≤ C.τ w)
    (q₁ : C.τ w ≤ 16*π)
    (N : |probe.light.transition (g t) - 247/625| ≤ 1/1000)
    (O : |probe.matter.transition (f t) - 601/625| ≤ 1/1000)
    (Q : |probe.light.transition (g w) - 499/625| ≤ 1/1000) :
    (617/625 < probe.matter.transition (f w) → 0 < Λ) ∧
      (probe.matter.transition (f w) < 580/625 → Λ < 0) := by
  have m₃ : probe.m = 3/4 := rfl
  obtain ⟨h, hpos, fit, x₀, tw, w₀, w₁, d₀, d₁⟩ :=
    probe_later_fit r.toMotion ut a₀ a₁ n₀ n₁ uw c₀ c₁ N O Q
  have V := r.vacuum e hpos.le ut uw x₀ tw fit
  have ret : probe.matter.transition (f w) = fringe (24/25) (3/4*C.τ w) := by
    rw [(r.toMotion.probabilities uw).1, probe_values.1, m₃]
  refine ⟨fun hi => ?_, fun lo => ?_⟩
  · by_contra! hΛ
    rw [ret] at hi
    rcases hΛ.lt_or_eq with n | z
    · have c := fringe_rises_late (by linarith) w₁
        (by linarith [V.2 n] : 3/4*C.τ w < 3/4*probe.source.time h (C.η w))
      linarith
    · subst z
      rw [r.cubic e hpos ut uw x₀ fit] at hi
      linarith
  · by_contra! hΛ
    rw [ret] at lo
    rcases hΛ.lt_or_eq with p | z
    · have c := fringe_rises_late w₀ (by linarith)
        (by linarith [V.1 p] : 3/4*probe.source.time h (C.η w) < 3/4*C.τ w)
      linarith
    · subst z
      rw [r.cubic e hpos ut uw x₀ fit] at lo
      linarith

/-- The later reading in a curved space. Under any natural response in a space
of curvature `k`, with the half cycles and inputs of `probe_later_margin`, a
matter return at `w` above `617/625` gives `Λ > 0` or `k < 0`, and one below
`580/625` gives `Λ < 0` or `k > 0`. -/
theorem probe_later_curved_margin {T : Natural} {Λ κ k : ℝ} {C : History} {f g : ℝ → Spin}
    {t w : ℝ} (e : T.Represents Λ κ) (r : probe.Curved k T C f g)
    (ut : t ∈ C.D) (a₀ : 0 ≤ C.η t) (a₁ : C.η t ≤ π) (n₀ : 4*π/3 ≤ C.τ t) (n₁ : C.τ t ≤ 8*π/3)
    (uw : w ∈ C.D) (c₀ : π ≤ C.η w) (c₁ : C.η w ≤ 2*π) (q₀ : 44*π/3 ≤ C.τ w)
    (q₁ : C.τ w ≤ 16*π)
    (N : |probe.light.transition (g t) - 247/625| ≤ 1/1000)
    (O : |probe.matter.transition (f t) - 601/625| ≤ 1/1000)
    (Q : |probe.light.transition (g w) - 499/625| ≤ 1/1000) :
    (617/625 < probe.matter.transition (f w) → 0 < Λ ∨ k < 0) ∧
      (probe.matter.transition (f w) < 580/625 → Λ < 0 ∨ 0 < k) := by
  have m₃ : probe.m = 3/4 := rfl
  obtain ⟨h, hpos, fit, x₀, tw, w₀, w₁, d₀, d₁⟩ :=
    probe_later_fit r.toMotion ut a₀ a₁ n₀ n₁ uw c₀ c₁ N O Q
  have V := r.departure e hpos.le ut uw x₀ tw fit
  have ret : probe.matter.transition (f w) = fringe (24/25) (3/4*C.τ w) := by
    rw [(r.toMotion.probabilities uw).1, probe_values.1, m₃]
  refine ⟨fun hi => ?_, fun lo => ?_⟩
  · by_contra! c
    obtain ⟨hΛ, hk⟩ := c
    by_cases z : Λ = 0 ∧ k = 0
    · obtain ⟨z₁, z₂⟩ := z
      subst z₁ z₂
      have := (probe_later_margin e r.flat ut a₀ a₁ n₀ n₁ uw c₀ c₁ q₀ q₁ N O Q).1 hi
      linarith
    · have q := V.2 hΛ hk (by
        by_contra! o
        exact z ⟨le_antisymm hΛ o.1, le_antisymm o.2 hk⟩)
      have c := fringe_rises_late (by linarith) w₁
        (by linarith : 3/4*C.τ w < 3/4*probe.source.time h (C.η w))
      rw [ret] at hi
      linarith
  · by_contra! c
    obtain ⟨hΛ, hk⟩ := c
    by_cases z : Λ = 0 ∧ k = 0
    · obtain ⟨z₁, z₂⟩ := z
      subst z₁ z₂
      have := (probe_later_margin e r.flat ut a₀ a₁ n₀ n₁ uw c₀ c₁ q₀ q₁ N O Q).2 lo
      linarith
    · have q := V.1 hΛ hk (by
        by_contra! o
        exact z ⟨le_antisymm o.1 hΛ, le_antisymm hk o.2⟩)
      have c := fringe_rises_late w₀ (by linarith)
        (by linarith : 3/4*probe.source.time h (C.η w) < 3/4*C.τ w)
      rw [ret] at lo
      linarith

/-- The sign of the curvature from the later reading. Under the calibrated
response, with the half cycles and inputs of `probe_later_margin`, a matter
return at `w` above `617/625` shows an open space, `k < 0`, and one below
`580/625` a closed space, `k > 0`. -/
theorem probe_later_open_margin {T : Natural} {κ k : ℝ} {C : History} {f g : ℝ → Spin}
    {t w : ℝ} (v : Calibrated T κ) (r : probe.Curved k T C f g)
    (ut : t ∈ C.D) (a₀ : 0 ≤ C.η t) (a₁ : C.η t ≤ π) (n₀ : 4*π/3 ≤ C.τ t) (n₁ : C.τ t ≤ 8*π/3)
    (uw : w ∈ C.D) (c₀ : π ≤ C.η w) (c₁ : C.η w ≤ 2*π) (q₀ : 44*π/3 ≤ C.τ w)
    (q₁ : C.τ w ≤ 16*π)
    (N : |probe.light.transition (g t) - 247/625| ≤ 1/1000)
    (O : |probe.matter.transition (f t) - 601/625| ≤ 1/1000)
    (Q : |probe.light.transition (g w) - 499/625| ≤ 1/1000) :
    (617/625 < probe.matter.transition (f w) → k < 0) ∧
      (probe.matter.transition (f w) < 580/625 → 0 < k) := by
  have e : T.Represents 0 κ := (T.represents_iff 0 κ).mpr ⟨v.scale,by rw [v.flat,mul_zero]⟩
  obtain ⟨a, b⟩ := probe_later_curved_margin e r ut a₀ a₁ n₀ n₁ uw c₀ c₁ q₀ q₁ N O Q
  exact ⟨fun hi => (a hi).resolve_left (lt_irrefl 0),
    fun lo => (b lo).resolve_left (lt_irrefl 0)⟩

end
end Theory.EventGeometry.Feedback
