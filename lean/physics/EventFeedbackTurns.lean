import math.EventFeedbackTurns
import physics.EventFeedbackLater

/-!
# Counted turning points

`EventFeedbackRecord` derives the half cycles of both clocks at the first two events, and that of
the light clock at the third, from records of the returns since the launch. The later event of
`EventFeedbackLater` lies on the sixth half cycle of the matter clock and on
the second of the light clock, so its records must count turning points.

A continuous increasing phase that is a multiple `2πn` at one moment, and next
makes its cosine one at a later moment, equals `2π(n+1)` there. Applied along
the returns of the matter clock to one, this fixes the matter phase at each of
them. Suppose that before a later event `w` the matter return equals one at
exactly five moments and afterwards reaches its minimum `529/625`, and that the
light return reaches its minimum `121/625` but never returns to one. Then the
matter phase at `w` lies between `11π` and `12π` and the light phase between
`π` and `2π`. With records of the second event these give every half-cycle
condition of `probe_later_vacuum` and `probe_later_margin`.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set

open Lovelock

/-- The records fix the half cycles at the second and at the later event. Take
`0 < t < x₁ < ⋯ < x₅ < w` with `w` in the domain. Suppose the light return never
equals its minimum `121/625` before `t`, equals it at some moment up to `w`, and
never returns to `1` between the launch and `w`. Suppose the matter return
equals its minimum `529/625` at some moment up to `t`, equals `1` between the
launch and `w` exactly at `x₁, …, x₅`, and equals `529/625` at some moment from
`x₅` to `w`. Then the half-cycle conditions of `probe_later_vacuum` hold. -/
theorem probe_later_halves {C : History} {f g : ℝ → Spin} {t w x₁ x₂ x₃ x₄ x₅ : ℝ}
    (r : probe.Motion C f g) (t₀ : 0 < t) (tx : t < x₁) (x₁₂ : x₁ < x₂) (x₂₃ : x₂ < x₃)
    (x₃₄ : x₃ < x₄) (x₄₅ : x₄ < x₅) (x₅w : x₅ < w) (uw : w ∈ C.D)
    (Rl : ∀ y ∈ Ico 0 t, probe.light.transition (g y) ≠ 121/625)
    (Ll : ∃ y ∈ Icc 0 w, probe.light.transition (g y) = 121/625)
    (Lo : ∀ y ∈ Ioo 0 w, probe.light.transition (g y) ≠ 1)
    (Rt : ∃ y ∈ Icc 0 t, probe.matter.transition (f y) = 529/625)
    (Ro : ∀ y ∈ Ioo 0 w, probe.matter.transition (f y) = 1 ↔
      y = x₁ ∨ y = x₂ ∨ y = x₃ ∨ y = x₄ ∨ y = x₅)
    (Rw : ∃ y ∈ Icc x₅ w, probe.matter.transition (f y) = 529/625) :
    t ∈ C.D ∧ 0 ≤ C.η t ∧ C.η t ≤ π ∧ 4*π/3 ≤ C.τ t ∧ C.τ t ≤ 8*π/3 ∧
      π ≤ C.η w ∧ C.η w ≤ 2*π ∧ 44*π/3 ≤ C.τ w ∧ C.τ w ≤ 16*π := by
  have π₀ := pi_pos
  have tw : t < w := by linarith
  have w₀ : 0 < w := by linarith
  have sub : Icc 0 w ⊆ C.D := (convex_iff_ordConnected.mp C.interval).out C.launch uw
  have ut : t ∈ C.D := sub ⟨t₀.le, tw.le⟩
  have ηc : ContinuousOn C.η (Icc 0 w) :=
    fun y hy => (C.light y (sub hy)).continuousAt.continuousWithinAt
  have τc : ContinuousOn (fun y => 3/4*C.τ y) (Icc 0 w) :=
    fun y hy => ((C.proper y (sub hy)).continuousAt.const_mul (3/4)).continuousWithinAt
  have τm : StrictMonoOn (fun y => 3/4*C.τ y) (Icc 0 w) := by
    intro a ha b hb ab
    have q := C.time_increases (sub ha) (sub hb) ab
    show 3/4*C.τ a < 3/4*C.τ b
    linarith
  have mat : ∀ y ∈ Icc 0 w,
      probe.matter.transition (f y) = 1 - 48/625*(1 - cos (3/4*C.τ y)) := by
    intro y hy
    rw [(r.probabilities (sub hy)).1, probe_values.1, probe_values.2.2.1, fringe]
    ring
  have lig : ∀ y ∈ Icc 0 w, probe.light.transition (g y) = 1 - 252/625*(1 - cos (C.η y)) := by
    intro y hy
    rw [(r.probabilities (sub hy)).2, probe_values.2.1, probe_values.2.2.2, one_mul, fringe]
    ring
  have τ0 : 3/4*C.τ 0 = 0 := by rw [C.proper0, mul_zero]
  -- The second event: light phase in `[0, π]`, matter phase in `[π, 2π]`.
  have ηt₀ : 0 ≤ C.η t := by
    have q := (C.light_increases.le_iff_le C.launch ut).mpr t₀.le
    rwa [C.light0] at q
  have ηt : C.η t ≤ π := by
    refine phase_below t₀.le (ηc.mono (Icc_subset_Icc_right tw.le)) (by rw [C.light0]; exact π₀)
      (fun y hy e => Rl y hy ?_)
    rw [lig y ⟨hy.1, hy.2.le.trans tw.le⟩, e, cos_pi]
    norm_num
  have τt : 3/4*C.τ t ≤ 2*π := by
    refine phase_below (φ := fun y => 3/4*C.τ y) t₀.le (τc.mono (Icc_subset_Icc_right tw.le))
      (by show 3/4*C.τ 0 < 2*π; rw [τ0]; positivity) (fun y hy => ?_)
    show 3/4*C.τ y ≠ 2*π
    intro e
    rcases hy.1.eq_or_lt with h | h
    · subst h
      rw [τ0] at e
      linarith
    · have m := mat y ⟨hy.1, hy.2.le.trans tw.le⟩
      rw [e, cos_two_pi] at m
      rcases (Ro y ⟨h, hy.2.trans tw⟩).mp (by rw [m]; norm_num) with c | c | c | c | c <;>
        linarith [hy.2]
  have τt' : π ≤ 3/4*C.τ t := by
    obtain ⟨y, hy, e⟩ := Rt
    have uy : y ∈ C.D := sub ⟨hy.1, hy.2.trans tw.le⟩
    rw [mat y ⟨hy.1, hy.2.trans tw.le⟩] at e
    have τy : 0 ≤ C.τ y := by
      have q := (C.time_increases.le_iff_le C.launch uy).mpr hy.1
      rwa [C.proper0] at q
    have τyt : C.τ y ≤ C.τ t := (C.time_increases.le_iff_le uy ut).mpr hy.2
    by_contra! h
    have c : cos π < cos (3/4*C.τ y) :=
      strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨π₀.le, le_rfl⟩ (by linarith)
    rw [cos_pi] at c
    linarith
  -- The later event: light phase in `[π, 2π]`.
  have ηw' : π ≤ C.η w := by
    obtain ⟨y, hy, e⟩ := Ll
    have uy : y ∈ C.D := sub hy
    rw [lig y hy] at e
    have ηy : 0 ≤ C.η y := by
      have q := (C.light_increases.le_iff_le C.launch uy).mpr hy.1
      rwa [C.light0] at q
    have ηyw : C.η y ≤ C.η w := (C.light_increases.le_iff_le uy uw).mpr hy.2
    by_contra! h
    have c : cos π < cos (C.η y) :=
      strictAntiOn_cos ⟨ηy, by linarith⟩ ⟨π₀.le, le_rfl⟩ (by linarith)
    rw [cos_pi] at c
    linarith
  have ηw : C.η w ≤ 2*π := by
    refine phase_below w₀.le ηc (by rw [C.light0]; positivity) (fun y hy e => ?_)
    rcases hy.1.eq_or_lt with h | h
    · subst h
      rw [C.light0] at e
      linarith
    · apply Lo y ⟨h, hy.2⟩
      rw [lig y (Ico_subset_Icc_self hy), e, cos_two_pi]
      norm_num
  -- The later event: matter phase in `[11π, 12π]`.
  have mw : 11*π ≤ 3/4*C.τ w ∧ 3/4*C.τ w ≤ 12*π := five_returns (φ := fun y => 3/4*C.τ y) τc τm
    τ0 (t₀.trans tx) x₁₂ x₂₃ x₃₄ x₄₅ x₅w
    (fun y hy => by
      show cos (3/4*C.τ y) = 1 ↔ _
      rw [← Ro y hy, mat y (Ioo_subset_Icc_self hy)]
      constructor <;> intro h <;> linarith)
    (by
      obtain ⟨y, hy, e⟩ := Rw
      refine ⟨y, hy, ?_⟩
      rw [mat y ⟨by linarith [hy.1], hy.2⟩] at e
      show cos (3/4*C.τ y) = -1
      linarith)
  exact ⟨ut, ηt₀, ηt, by linarith, by linarith, ηw', ηw, by linarith [mw.1], by linarith [mw.2]⟩

/-- The vacuum term read at a later event, with records in place of half
cycles. Under any natural response in flat space, take the readings of
`probe_later_vacuum` and the records of `probe_later_halves`. Then the matter
return at `w` lies above, at or below `601/625` as `Λ` is positive, zero or
negative. -/
theorem probe_recorded_later_vacuum {T : Natural} {Λ κ : ℝ} {C : History} {f g : ℝ → Spin}
    {t w x₁ x₂ x₃ x₄ x₅ : ℝ} (e : T.Represents Λ κ) (r : probe.Coupled T C f g)
    (t₀ : 0 < t) (tx : t < x₁) (x₁₂ : x₁ < x₂) (x₂₃ : x₂ < x₃) (x₃₄ : x₃ < x₄) (x₄₅ : x₄ < x₅)
    (x₅w : x₅ < w) (uw : w ∈ C.D)
    (Rl : ∀ y ∈ Ico 0 t, probe.light.transition (g y) ≠ 121/625)
    (Ll : ∃ y ∈ Icc 0 w, probe.light.transition (g y) = 121/625)
    (Lo : ∀ y ∈ Ioo 0 w, probe.light.transition (g y) ≠ 1)
    (Rt : ∃ y ∈ Icc 0 t, probe.matter.transition (f y) = 529/625)
    (Ro : ∀ y ∈ Ioo 0 w, probe.matter.transition (f y) = 1 ↔
      y = x₁ ∨ y = x₂ ∨ y = x₃ ∨ y = x₄ ∨ y = x₅)
    (Rw : ∃ y ∈ Icc x₅ w, probe.matter.transition (f y) = 529/625)
    (N : probe.light.transition (g t) = 247/625) (O : probe.matter.transition (f t) = 601/625)
    (Q : probe.light.transition (g w) = 499/625) :
    (0 < Λ ↔ 601/625 < probe.matter.transition (f w)) ∧
    (Λ = 0 ↔ probe.matter.transition (f w) = 601/625) ∧
    (Λ < 0 ↔ probe.matter.transition (f w) < 601/625) := by
  obtain ⟨ut, a₀, a₁, n₀, n₁, c₀, c₁, q₀, q₁⟩ :=
    probe_later_halves r.toMotion t₀ tx x₁₂ x₂₃ x₃₄ x₄₅ x₅w uw Rl Ll Lo Rt Ro Rw
  exact probe_later_vacuum e r ut a₀ a₁ n₀ n₁ uw c₀ c₁ q₀ q₁ N O Q

/-- The later reading at finite precision, with records in place of half
cycles. Under any natural response in flat space, take the records of
`probe_later_halves` and inputs within `1/1000` of `247/625`, `601/625` and
`499/625`. A matter return at `w` above `617/625` gives `Λ > 0`, and one below
`580/625` gives `Λ < 0`. -/
theorem probe_recorded_later_margin {T : Natural} {Λ κ : ℝ} {C : History} {f g : ℝ → Spin}
    {t w x₁ x₂ x₃ x₄ x₅ : ℝ} (e : T.Represents Λ κ) (r : probe.Coupled T C f g)
    (t₀ : 0 < t) (tx : t < x₁) (x₁₂ : x₁ < x₂) (x₂₃ : x₂ < x₃) (x₃₄ : x₃ < x₄) (x₄₅ : x₄ < x₅)
    (x₅w : x₅ < w) (uw : w ∈ C.D)
    (Rl : ∀ y ∈ Ico 0 t, probe.light.transition (g y) ≠ 121/625)
    (Ll : ∃ y ∈ Icc 0 w, probe.light.transition (g y) = 121/625)
    (Lo : ∀ y ∈ Ioo 0 w, probe.light.transition (g y) ≠ 1)
    (Rt : ∃ y ∈ Icc 0 t, probe.matter.transition (f y) = 529/625)
    (Ro : ∀ y ∈ Ioo 0 w, probe.matter.transition (f y) = 1 ↔
      y = x₁ ∨ y = x₂ ∨ y = x₃ ∨ y = x₄ ∨ y = x₅)
    (Rw : ∃ y ∈ Icc x₅ w, probe.matter.transition (f y) = 529/625)
    (N : |probe.light.transition (g t) - 247/625| ≤ 1/1000)
    (O : |probe.matter.transition (f t) - 601/625| ≤ 1/1000)
    (Q : |probe.light.transition (g w) - 499/625| ≤ 1/1000) :
    (617/625 < probe.matter.transition (f w) → 0 < Λ) ∧
      (probe.matter.transition (f w) < 580/625 → Λ < 0) := by
  obtain ⟨ut, a₀, a₁, n₀, n₁, c₀, c₁, q₀, q₁⟩ :=
    probe_later_halves r.toMotion t₀ tx x₁₂ x₂₃ x₃₄ x₄₅ x₅w uw Rl Ll Lo Rt Ro Rw
  exact probe_later_margin e r ut a₀ a₁ n₀ n₁ uw c₀ c₁ q₀ q₁ N O Q

/-- The sign of the curvature from the later reading, with records in place of
half cycles. Under the calibrated response, with the records of
`probe_later_halves` and the inputs of `probe_recorded_later_margin`, a matter
return at `w` above `617/625` shows an open space and one below `580/625` a
closed space. -/
theorem probe_recorded_later_open_margin {T : Natural} {κ k : ℝ} {C : History}
    {f g : ℝ → Spin} {t w x₁ x₂ x₃ x₄ x₅ : ℝ} (v : Calibrated T κ) (r : probe.Curved k T C f g)
    (t₀ : 0 < t) (tx : t < x₁) (x₁₂ : x₁ < x₂) (x₂₃ : x₂ < x₃) (x₃₄ : x₃ < x₄) (x₄₅ : x₄ < x₅)
    (x₅w : x₅ < w) (uw : w ∈ C.D)
    (Rl : ∀ y ∈ Ico 0 t, probe.light.transition (g y) ≠ 121/625)
    (Ll : ∃ y ∈ Icc 0 w, probe.light.transition (g y) = 121/625)
    (Lo : ∀ y ∈ Ioo 0 w, probe.light.transition (g y) ≠ 1)
    (Rt : ∃ y ∈ Icc 0 t, probe.matter.transition (f y) = 529/625)
    (Ro : ∀ y ∈ Ioo 0 w, probe.matter.transition (f y) = 1 ↔
      y = x₁ ∨ y = x₂ ∨ y = x₃ ∨ y = x₄ ∨ y = x₅)
    (Rw : ∃ y ∈ Icc x₅ w, probe.matter.transition (f y) = 529/625)
    (N : |probe.light.transition (g t) - 247/625| ≤ 1/1000)
    (O : |probe.matter.transition (f t) - 601/625| ≤ 1/1000)
    (Q : |probe.light.transition (g w) - 499/625| ≤ 1/1000) :
    (617/625 < probe.matter.transition (f w) → k < 0) ∧
      (probe.matter.transition (f w) < 580/625 → 0 < k) := by
  obtain ⟨ut, a₀, a₁, n₀, n₁, c₀, c₁, q₀, q₁⟩ :=
    probe_later_halves r.toMotion t₀ tx x₁₂ x₂₃ x₃₄ x₄₅ x₅w uw Rl Ll Lo Rt Ro Rw
  exact probe_later_open_margin v r ut a₀ a₁ n₀ n₁ uw c₀ c₁ q₀ q₁ N O Q

end
end Theory.EventGeometry.Feedback
