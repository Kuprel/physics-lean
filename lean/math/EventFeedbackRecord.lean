import math.EventFeedbackSigns

/-!
# Half cycles from the records

Every probe theorem places the phases of the two clocks on known half cycles
at its events: the light phase at most `π`, the matter phase at most `π` at the
first event and between `π` and `2π` at the second. A single periodic reading
cannot supply this. The records of the two returns between the launch and the
events can. A phase that passed `π` or `2π` would, by the intermediate value
theorem, have put its return at a turning point earlier: at its minimum, `121/625`
for the light clock and `529/625` for the matter clock, or back at `1`.

`probe_halves` and `probe_last_half` derive every half-cycle hypothesis from
such records. `probe_recorded_vacuum` and `probe_recorded_signs` restate the
reading of the vacuum term in flat space and the signs of both constants in
curved space with records in place of half cycles.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set

open Lovelock

/-- A continuous phase that starts below `c` and never equals `c` before `t`
is at most `c` at `t`. -/
theorem phase_below {φ : ℝ → ℝ} {t c : ℝ} (t₀ : 0 ≤ t) (hφ : ContinuousOn φ (Icc 0 t))
    (h₀ : φ 0 < c) (avoid : ∀ y ∈ Ico 0 t, φ y ≠ c) : φ t ≤ c := by
  by_contra! h
  obtain ⟨y, hy, e⟩ := intermediate_value_Ioo t₀ hφ ⟨h₀, h⟩
  exact avoid y ⟨hy.1.le, hy.2⟩ e

/-- The records fix the half cycles at two events. Take a probe history and
events `0 < s < t` with `t` in its domain. Suppose that before `t` the light
return never equals its minimum `121/625`, that before `s` the matter return
never equals its minimum `529/625`, that it does equal it at some label up to
`t`, and that strictly between the launch and `t` it never equals `1`. Then the
light phase lies in `[0, π]` at both events, and the matter phase lies in its
first half cycle at `s` and in its second at `t`. -/
theorem probe_halves {C : History} {f g : ℝ → Spin} {s t : ℝ} (r : probe.Motion C f g)
    (s₀ : 0 < s) (st : s < t) (u : t ∈ C.D)
    (Rl : ∀ y ∈ Ico 0 t, probe.light.transition (g y) ≠ 121/625)
    (Rs : ∀ y ∈ Ico 0 s, probe.matter.transition (f y) ≠ 529/625)
    (Rt : ∃ y ∈ Icc 0 t, probe.matter.transition (f y) = 529/625)
    (Rf : ∀ y ∈ Ioo 0 t, probe.matter.transition (f y) ≠ 1) :
    s ∈ C.D ∧ 0 < C.η s ∧ C.η s ≤ π ∧ C.τ s ≤ 4*π/3 ∧
      0 ≤ C.η t ∧ C.η t ≤ π ∧ 4*π/3 ≤ C.τ t ∧ C.τ t ≤ 8*π/3 := by
  have π₀ := pi_pos
  have t₀ : 0 < t := s₀.trans st
  have sub : Icc 0 t ⊆ C.D := (convex_iff_ordConnected.mp C.interval).out C.launch u
  have us : s ∈ C.D := sub ⟨s₀.le, st.le⟩
  have ηc : ContinuousOn C.η (Icc 0 t) :=
    fun y hy => (C.light y (sub hy)).continuousAt.continuousWithinAt
  have τc : ContinuousOn (fun y => 3/4*C.τ y) (Icc 0 t) :=
    fun y hy => ((C.proper y (sub hy)).continuousAt.const_mul (3/4)).continuousWithinAt
  have ηs : 0 < C.η s := by
    have q := (C.light_increases.lt_iff_lt C.launch us).mpr s₀
    rwa [C.light0] at q
  have ηst : C.η s < C.η t := (C.light_increases.lt_iff_lt us u).mpr st
  -- The light phase has not reached `π` by `t`.
  have ηt : C.η t ≤ π := by
    refine phase_below t₀.le ηc (by rw [C.light0]; exact π₀) (fun y hy e => ?_)
    apply Rl y hy
    rw [(r.probabilities (sub (Ico_subset_Icc_self hy))).2, probe_values.2.1, probe_values.2.2.2,
      one_mul, e, fringe, cos_pi]
    norm_num
  -- The matter phase has not reached `π` by `s`.
  have τs : 3/4*C.τ s ≤ π := by
    refine phase_below (φ := fun y => 3/4*C.τ y) s₀.le (τc.mono (Icc_subset_Icc_right st.le))
      (by show 3/4*C.τ 0 < π; rw [C.proper0, mul_zero]; exact π₀) (fun y hy => ?_)
    show 3/4*C.τ y ≠ π
    intro e
    apply Rs y hy
    rw [(r.probabilities (sub ⟨hy.1, hy.2.le.trans st.le⟩)).1, probe_values.1, probe_values.2.2.1,
      e, fringe, cos_pi]
    norm_num
  -- The matter phase has not reached `2π` by `t`.
  have τt : 3/4*C.τ t ≤ 2*π := by
    refine phase_below (φ := fun y => 3/4*C.τ y) t₀.le τc
      (by show 3/4*C.τ 0 < 2*π; rw [C.proper0, mul_zero]; positivity) (fun y hy => ?_)
    show 3/4*C.τ y ≠ 2*π
    intro e
    rcases hy.1.eq_or_lt with h | h
    · subst h
      rw [C.proper0] at e
      linarith
    · apply Rf y ⟨h, hy.2⟩
      rw [(r.probabilities (sub (Ico_subset_Icc_self hy))).1, probe_values.1, probe_values.2.2.1,
        e, fringe, cos_two_pi]
      norm_num
  -- The matter phase has passed `π` by `t`.
  have τt' : π ≤ 3/4*C.τ t := by
    obtain ⟨y, hy, e⟩ := Rt
    have uy : y ∈ C.D := sub hy
    rw [(r.probabilities uy).1, probe_values.1, probe_values.2.2.1, fringe] at e
    have τy : 0 ≤ C.τ y := by
      have q := (C.time_increases.le_iff_le C.launch uy).mpr hy.1
      rwa [C.proper0] at q
    have τyt : C.τ y ≤ C.τ t := (C.time_increases.le_iff_le uy u).mpr hy.2
    by_contra! h
    have c : cos π < cos (3/4*C.τ y) :=
      strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨π₀.le, le_rfl⟩ (by linarith)
    rw [cos_pi] at c
    linarith
  exact ⟨us, ηs, ηst.le.trans ηt, by linarith, (ηs.trans ηst).le, ηt, by linarith, by linarith⟩

/-- The light record fixes the half cycle at a later event. If `0 < t < w`,
with `w` in the domain, and before `w` the light return never equals its
minimum `121/625`, then the light phase at `w` lies in `[0, π]`. -/
theorem probe_last_half {C : History} {f g : ℝ → Spin} {t w : ℝ} (r : probe.Motion C f g)
    (t₀ : 0 < t) (tw : t < w) (uw : w ∈ C.D)
    (Rw : ∀ y ∈ Ico 0 w, probe.light.transition (g y) ≠ 121/625) :
    t ∈ C.D ∧ 0 ≤ C.η w ∧ C.η w ≤ π := by
  have sub : Icc 0 w ⊆ C.D := (convex_iff_ordConnected.mp C.interval).out C.launch uw
  have u : t ∈ C.D := sub ⟨t₀.le, tw.le⟩
  have ηw : 0 ≤ C.η w := by
    have q := (C.light_increases.le_iff_le C.launch uw).mpr (t₀.trans tw).le
    rwa [C.light0] at q
  refine ⟨u, ηw, phase_below (t₀.trans tw).le
    (fun y hy => (C.light y (sub hy)).continuousAt.continuousWithinAt)
    (by rw [C.light0]; exact pi_pos) (fun y hy e => ?_)⟩
  apply Rw y hy
  rw [(r.probabilities (sub (Ico_subset_Icc_self hy))).2, probe_values.2.1, probe_values.2.2.2,
    one_mul, e, fringe, cos_pi]
  norm_num

/-- The fourth return reads the sign of the vacuum term, with records in place
of half cycles. Under any natural response in flat space, take events
`0 < s < t` with the readings of `probe_vacuum` and the records of
`probe_halves`. Then the fourth return lies above, at or below `601/625` as `Λ`
is positive, zero or negative. -/
theorem probe_recorded_vacuum {T : Natural} {Λ κ : ℝ} {C : History} {f g : ℝ → Spin} {s t : ℝ}
    (e : T.Represents Λ κ) (r : probe.Coupled T C f g)
    (s₀ : 0 < s) (st : s < t) (u : t ∈ C.D)
    (Rl : ∀ y ∈ Ico 0 t, probe.light.transition (g y) ≠ 121/625)
    (Rs : ∀ y ∈ Ico 0 s, probe.matter.transition (f y) ≠ 529/625)
    (Rt : ∃ y ∈ Icc 0 t, probe.matter.transition (f y) = 529/625)
    (Rf : ∀ y ∈ Ioo 0 t, probe.matter.transition (f y) ≠ 1)
    (L : probe.light.transition (g s) = 499/625) (M : probe.matter.transition (f s) = 577/625)
    (N : probe.light.transition (g t) = 247/625) :
    (0 < Λ ↔ 601/625 < probe.matter.transition (f t)) ∧
    (Λ = 0 ↔ probe.matter.transition (f t) = 601/625) ∧
    (Λ < 0 ↔ probe.matter.transition (f t) < 601/625) := by
  obtain ⟨us, l₀, l₁, m₁, b₀, b₁, n₀, n₁⟩ := probe_halves r.toMotion s₀ st u Rl Rs Rt Rf
  exact probe_vacuum e r us l₀ l₁ m₁ u b₀ b₁ n₀ n₁ L M N

/-- The signs of both constants, with records in place of half cycles. Under
any natural response with `|Λ|π² ≤ 1/30`, in a space of curvature `k` with
`|k|π² ≤ 1/3`, take events `0 < s < t < w` with the readings of `probe_signs`.
Suppose the light return never equals `121/625` before `w`, and the matter
record satisfies the conditions of `probe_halves`. Then the conclusions of
`probe_signs` hold. -/
theorem probe_recorded_signs {T : Natural} {Λ κ k : ℝ} {C : History} {f g : ℝ → Spin}
    {s t w : ℝ} (e : T.Represents Λ κ) (r : probe.Curved k T C f g)
    (s₀ : 0 < s) (st : s < t) (tw : t < w) (uw : w ∈ C.D)
    (Rw : ∀ y ∈ Ico 0 w, probe.light.transition (g y) ≠ 121/625)
    (Rs : ∀ y ∈ Ico 0 s, probe.matter.transition (f y) ≠ 529/625)
    (Rt : ∃ y ∈ Icc 0 t, probe.matter.transition (f y) = 529/625)
    (Rf : ∀ y ∈ Ioo 0 t, probe.matter.transition (f y) ≠ 1)
    (L : probe.light.transition (g s) = 499/625) (M : probe.matter.transition (f s) = 577/625)
    (N : probe.light.transition (g t) = 247/625) (O : probe.light.transition (g w) = 121/625)
    (small : |Λ| * π^2 ≤ 1/30) (bent : |k| * π^2 ≤ 1/3) (D₀ : C.τ t/π - 20/9 ≠ 0) :
    ((C.τ w/π - 5)/(C.τ t/π - 20/9) ≤ 59/10 →
        Λ*(C.τ t/π - 20/9) < 0 ∧ k*(C.τ t/π - 20/9) < 0) ∧
      (32/5 ≤ (C.τ w/π - 5)/(C.τ t/π - 20/9) → (C.τ w/π - 5)/(C.τ t/π - 20/9) ≤ 21/2 →
        0 < Λ*(C.τ t/π - 20/9) ∧ k*(C.τ t/π - 20/9) < 0) ∧
      (29/2 ≤ (C.τ w/π - 5)/(C.τ t/π - 20/9) →
        0 < Λ*(C.τ t/π - 20/9) ∧ 0 < k*(C.τ t/π - 20/9)) := by
  obtain ⟨u, c₀, c₁⟩ := probe_last_half r.toMotion (s₀.trans st) tw uw Rw
  obtain ⟨us, l₀, l₁, m₁, b₀, b₁, n₀, n₁⟩ := probe_halves r.toMotion s₀ st u
    (fun y hy => Rw y ⟨hy.1, hy.2.trans tw⟩) Rs Rt Rf
  exact probe_signs e r us l₀ l₁ m₁ u b₀ b₁ n₀ n₁ uw c₀ c₁ L M N O small bent D₀

end
end Theory.EventGeometry.Feedback
