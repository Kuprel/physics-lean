import math.EventFeedbackLater

/-!
# Counted turning points

`EventFeedbackRecord` derives the half cycles at the first three events from
records of the returns since the launch. The later event of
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

/-- A continuous increasing phase whose cosine is one at `a` and at `b > a`, and
nowhere between, advances by exactly `2π` from `a` to `b`. -/
theorem next_return {φ : ℝ → ℝ} {a b c : ℝ} (ab : a < b)
    (hφ : ContinuousOn φ (Icc a b)) (mono : StrictMonoOn φ (Icc a b))
    (ha : φ a = c) (hc : cos c = 1) (hb : cos (φ b) = 1) (gap : ∀ y ∈ Ioo a b, cos (φ y) ≠ 1) :
    φ b = c + 2*π := by
  have π₀ := pi_pos
  obtain ⟨n, hn⟩ := (cos_eq_one_iff _).mp hc
  obtain ⟨m, hm⟩ := (cos_eq_one_iff _).mp hb
  have lt : φ a < φ b := mono ⟨le_rfl, ab.le⟩ ⟨ab.le, le_rfl⟩ ab
  rw [ha, ← hn, ← hm] at lt
  have nm : n < m := by
    have : (n:ℝ) < m := lt_of_mul_lt_mul_right lt (by positivity)
    exact_mod_cast this
  rcases (Int.add_one_le_iff.mpr nm).eq_or_lt with e | e
  · rw [← hm, ← hn, ← e]
    push_cast
    ring
  · exfalso
    have h₁ : φ a < ((n+1:ℤ):ℝ)*(2*π) := by
      rw [ha, ← hn]
      push_cast
      linarith
    have h₂ : ((n+1:ℤ):ℝ)*(2*π) < φ b := by
      rw [← hm]
      have : ((n+1:ℤ):ℝ) < m := by exact_mod_cast e
      exact mul_lt_mul_of_pos_right this (by positivity)
    obtain ⟨y, hy, ey⟩ := intermediate_value_Ioo ab.le hφ ⟨h₁, h₂⟩
    exact gap y hy (by rw [ey]; exact cos_int_mul_two_pi (n+1))

/-- A phase counted through five returns. Let a continuous increasing phase start
at `0` on `[0, w]`. Suppose its cosine equals one at exactly the five moments
`x₁ < ⋯ < x₅` of `(0, w)`, and equals `-1` somewhere in `[x₅, w]`. Then the phase
at `w` lies between `11π` and `12π`. -/
theorem five_returns {φ : ℝ → ℝ} {w x₁ x₂ x₃ x₄ x₅ : ℝ} (hφ : ContinuousOn φ (Icc 0 w))
    (mono : StrictMonoOn φ (Icc 0 w)) (φ₀ : φ 0 = 0)
    (x₀ : 0 < x₁) (x₁₂ : x₁ < x₂) (x₂₃ : x₂ < x₃) (x₃₄ : x₃ < x₄) (x₄₅ : x₄ < x₅) (x₅w : x₅ < w)
    (ones : ∀ y ∈ Ioo 0 w, cos (φ y) = 1 ↔ y = x₁ ∨ y = x₂ ∨ y = x₃ ∨ y = x₄ ∨ y = x₅)
    (low : ∃ y ∈ Icc x₅ w, cos (φ y) = -1) :
    11*π ≤ φ w ∧ φ w ≤ 12*π := by
  have π₀ := pi_pos
  have one : ∀ {y}, y ∈ Ioo 0 w → cos (φ y) = 1 →
      y = x₁ ∨ y = x₂ ∨ y = x₃ ∨ y = x₄ ∨ y = x₅ := fun hy e => (ones _ hy).mp e
  have at_x : ∀ {y}, (y = x₁ ∨ y = x₂ ∨ y = x₃ ∨ y = x₄ ∨ y = x₅) → cos (φ y) = 1 := by
    intro y h
    have hy : y ∈ Ioo 0 w := by
      rcases h with h | h | h | h | h <;> subst h <;> exact ⟨by linarith, by linarith⟩
    exact (ones _ hy).mpr h
  have step : ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ w → cos (φ a) = 1 → cos (φ b) = 1 →
      (∀ y ∈ Ioo a b, ¬(y = x₁ ∨ y = x₂ ∨ y = x₃ ∨ y = x₄ ∨ y = x₅)) → φ b = φ a + 2*π := by
    intro a b a₀ ab bw ha hb no
    exact next_return ab (hφ.mono (Icc_subset_Icc a₀ bw)) (mono.mono (Icc_subset_Icc a₀ bw)) rfl
      ha hb (fun y hy e => no y hy (one ⟨by linarith [hy.1], by linarith [hy.2]⟩ e))
  have e₁ : φ x₁ = 2*π := by
    have q := step le_rfl x₀ (by linarith) (by rw [φ₀, cos_zero]) (at_x (Or.inl rfl))
      (fun y hy h => by rcases h with h | h | h | h | h <;> linarith [hy.1, hy.2])
    linarith
  have e₂ : φ x₂ = 4*π := by
    have q := step x₀.le x₁₂ (by linarith) (at_x (Or.inl rfl)) (at_x (Or.inr (Or.inl rfl)))
      (fun y hy h => by rcases h with h | h | h | h | h <;> linarith [hy.1, hy.2])
    linarith
  have e₃ : φ x₃ = 6*π := by
    have q := step (by linarith) x₂₃ (by linarith) (at_x (Or.inr (Or.inl rfl)))
      (at_x (Or.inr (Or.inr (Or.inl rfl))))
      (fun y hy h => by rcases h with h | h | h | h | h <;> linarith [hy.1, hy.2])
    linarith
  have e₄ : φ x₄ = 8*π := by
    have q := step (by linarith) x₃₄ (by linarith) (at_x (Or.inr (Or.inr (Or.inl rfl))))
      (at_x (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      (fun y hy h => by rcases h with h | h | h | h | h <;> linarith [hy.1, hy.2])
    linarith
  have e₅ : φ x₅ = 10*π := by
    have q := step (by linarith) x₄₅ x₅w.le (at_x (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      (at_x (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      (fun y hy h => by rcases h with h | h | h | h | h <;> linarith [hy.1, hy.2])
    linarith
  constructor
  · obtain ⟨y, hy, ey⟩ := low
    obtain ⟨j, hj⟩ := (cos_eq_one_iff (φ y - π)).mp (by rw [cos_sub_pi, ey]; norm_num)
    have m₁ : φ x₅ ≤ φ y :=
      mono.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith [hy.1], hy.2⟩ hy.1
    have m₂ : φ y ≤ φ w := mono.monotoneOn ⟨by linarith [hy.1], hy.2⟩ ⟨by linarith, le_rfl⟩ hy.2
    rw [e₅] at m₁
    have j₄ : (4:ℝ) < j := by nlinarith
    have j₅ : (5:ℤ) ≤ j := by
      have : (4:ℤ) < j := by exact_mod_cast j₄
      omega
    have : (5:ℝ) ≤ j := by exact_mod_cast j₅
    nlinarith
  · by_contra! h
    obtain ⟨y, hy, ey⟩ := intermediate_value_Ioo x₅w.le
      (hφ.mono (Icc_subset_Icc (by linarith) le_rfl))
      (show 12*π ∈ Ioo (φ x₅) (φ w) from ⟨by rw [e₅]; linarith, h⟩)
    have c : cos (φ y) = 1 := by
      rw [ey, show 12*π = ((6:ℤ):ℝ)*(2*π) by push_cast; ring, cos_int_mul_two_pi]
    rcases one ⟨by linarith [hy.1], hy.2⟩ c with h | h | h | h | h <;> linarith [hy.1]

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
