import math.EventFeedbackTurns

/-!
# Counted returns decide the sign for any constants

The later reading of `EventFeedbackLater` needs the matter phase at the later
event between `11π` and `12π`, which holds only for small constants. Counts
of turning points remove that restriction. A continuous increasing phase that
starts in `[0, 2π)` passes a multiple of `2π` at each moment where its cosine
is one. So if its cosine is one at `n` moments, the phase has reached `2πn`.
If every such moment is among `n` given ones, it stays below `2π(n+1)`.

With inputs known to within `1/1000`, the cubic fitted at the second event
puts the matter phase at the later event strictly between `11π` and `12π`.
If the matter return equals one at six moments up to the later event, proper
time is ahead of the cubic. If it equals its minimum `529/625` at no more than
five, proper time is behind it. Under any natural response the first count
gives `Λ > 0` or `k < 0` and the second `Λ < 0` or `k > 0`, with no bound on
the constants. Otherwise the counts place the matter phase between `11π` and
`12π`, and the thresholds of `probe_later_curved_margin` apply. At the second
event the cubic fitted at the first puts the matter phase strictly between
`π` and `2π`. A return to one before the second event, or no minimum before
it, decides in the same way.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set

open Lovelock

/-- An increasing phase passes `2π` at each moment where its cosine is one.
Let `φ` increase strictly on `[0, w]` with `φ 0 ≥ 0`. If its cosine is one at
the points of an increasing list in `(0, w]`, then `φ w` is at least `2π` times
the length of the list. -/
theorem count_lower {φ : ℝ → ℝ} {w : ℝ} (w₀ : 0 ≤ w) (mono : StrictMonoOn φ (Icc 0 w))
    (c₀ : 0 ≤ φ 0) {l : List ℝ} (sorted : l.Pairwise (· < ·))
    (ones : ∀ y ∈ l, y ∈ Ioc 0 w ∧ cos (φ y) = 1) : 2*π*l.length ≤ φ w := by
  have π₀ := pi_pos
  suffices key : ∀ (l : List ℝ) (b : ℝ) (j : ℤ), l.Pairwise (· < ·) → b ∈ Icc 0 w →
      2*π*(j:ℝ) ≤ φ b → (∀ y ∈ l, b < y ∧ y ≤ w ∧ cos (φ y) = 1) →
      2*π*((j:ℝ) + l.length) ≤ φ w by
    have q := key l 0 0 sorted ⟨le_rfl, w₀⟩ (by simpa using c₀)
      (fun y hy => ⟨(ones y hy).1.1, (ones y hy).1.2, (ones y hy).2⟩)
    simpa using q
  intro l
  induction l with
  | nil =>
    intro b j _ hb hj _
    have m : φ b ≤ φ w := mono.monotoneOn hb ⟨w₀, le_rfl⟩ hb.2
    rw [List.length_nil, Nat.cast_zero, add_zero]
    linarith
  | cons y rest ih =>
    intro b j hs hb hj hl
    obtain ⟨hby, yw, cy⟩ := hl y List.mem_cons_self
    obtain ⟨n, hn⟩ := (cos_eq_one_iff _).mp cy
    have hy : y ∈ Icc 0 w := ⟨by linarith [hb.1], yw⟩
    have lt : φ b < φ y := mono hb hy hby
    have jn : (j:ℝ) < n := by
      have : 2*π*(j:ℝ) < 2*π*(n:ℝ) := by
        rw [show 2*π*(n:ℝ) = (n:ℝ)*(2*π) by ring, hn]
        linarith
      exact lt_of_mul_lt_mul_left this (by positivity)
    have jn' : j + 1 ≤ n := by
      have : j < n := by exact_mod_cast jn
      omega
    have jn'' : (j:ℝ) + 1 ≤ n := by exact_mod_cast jn'
    have hy' : 2*π*((j+1:ℤ):ℝ) ≤ φ y := by
      rw [← hn]
      push_cast
      nlinarith [jn'', π₀]
    have q := ih y (j+1) (List.pairwise_cons.mp hs).2 hy hy' (fun z hz => by
      obtain ⟨_, zw, cz⟩ := hl z (List.mem_cons_of_mem y hz)
      exact ⟨(List.pairwise_cons.mp hs).1 z hz, zw, cz⟩)
    rw [List.length_cons]
    push_cast at q ⊢
    linarith

/-- A continuous phase cannot pass `2π` more often than its cosine is one. Let
`φ` be continuous on `[0, w]` with `φ 0 < 2π`. If every moment of `(0, w]` where
its cosine is one lies in a list, then `φ w` is less than `2π` times one more
than the length of the list. -/
theorem count_upper {φ : ℝ → ℝ} {w : ℝ} (w₀ : 0 ≤ w) (hφ : ContinuousOn φ (Icc 0 w))
    (c₁ : φ 0 < 2*π) {l : List ℝ}
    (ones : ∀ y ∈ Ioc 0 w, cos (φ y) = 1 → y ∈ l) : φ w < 2*π*(l.length + 1) := by
  have π₀ := pi_pos
  by_contra! h
  have reach : ∀ j ∈ Finset.Icc 1 (l.length + 1), ∃ y ∈ l, φ y = 2*π*j := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have j₁ : (1:ℝ) ≤ j := by exact_mod_cast hj.1
    have j₂ : (j:ℝ) ≤ l.length + 1 := by exact_mod_cast hj.2
    obtain ⟨y, hy, ey⟩ := intermediate_value_Icc w₀ hφ
      (show 2*π*(j:ℝ) ∈ Icc (φ 0) (φ w) from ⟨by nlinarith, by nlinarith⟩)
    have y₀ : 0 < y := by
      rcases hy.1.eq_or_lt with e | e
      · rw [← e] at ey
        nlinarith
      · exact e
    refine ⟨y, ones y ⟨y₀, hy.2⟩ ?_, ey⟩
    rw [ey, show 2*π*(j:ℝ) = (j:ℝ)*(2*π) by ring]
    exact cos_nat_mul_two_pi j
  have sub : (Finset.Icc 1 (l.length + 1)).image (fun j : ℕ => 2*π*(j:ℝ)) ⊆
      l.toFinset.image φ := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y, hy, ey⟩ := reach j hj
    exact Finset.mem_image.mpr ⟨y, List.mem_toFinset.mpr hy, ey⟩
  have inj : Function.Injective (fun j : ℕ => 2*π*(j:ℝ)) := by
    intro a b e
    have e' : 2*π*(a:ℝ) = 2*π*(b:ℝ) := e
    have : (a:ℝ) = b := mul_left_cancel₀ (by positivity) e'
    exact_mod_cast this
  have k₁ := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj, Nat.card_Icc] at k₁
  have k₂ : (l.toFinset.image φ).card ≤ l.toFinset.card := Finset.card_image_le
  have k₃ := List.toFinset_card_le l
  omega

/-- The matter phase `3τ/4` of a probe motion is continuous and increasing on
`[0, w]`, vanishes at the launch, and gives the matter return. -/
theorem probe_matter_phase {C : History} {f g : ℝ → Spin} {w : ℝ} (r : probe.Motion C f g)
    (uw : w ∈ C.D) :
    ContinuousOn (fun y => 3/4*C.τ y) (Icc 0 w) ∧ StrictMonoOn (fun y => 3/4*C.τ y) (Icc 0 w) ∧
      3/4*C.τ 0 = 0 ∧
      ∀ y ∈ Icc 0 w, probe.matter.transition (f y) = 1 - 48/625*(1 - cos (3/4*C.τ y)) := by
  have sub : Icc 0 w ⊆ C.D := (convex_iff_ordConnected.mp C.interval).out C.launch uw
  refine ⟨fun y hy => ((C.proper y (sub hy)).continuousAt.const_mul (3/4)).continuousWithinAt,
    ?_, by rw [C.proper0, mul_zero], fun y hy => ?_⟩
  · intro a ha b hb ab
    have q := C.time_increases (sub ha) (sub hb) ab
    show 3/4*C.τ a < 3/4*C.τ b
    linarith
  · rw [(r.probabilities (sub hy)).1, probe_values.1, probe_values.2.2.1, fringe]
    ring

/-- The cubic phase of `probe_fit` lies strictly between `π` and `2π`. -/
theorem second_strict {V : ℝ} (v₀ : π ≤ V) (v₁ : V ≤ 2*π)
    (d : |fringe (24/25) V - 601/625| ≤ 7/625) : π < V ∧ V < 2*π := by
  obtain ⟨d₀, d₁⟩ := abs_le.mp d
  refine ⟨lt_of_le_of_ne v₀ fun e => ?_, lt_of_le_of_ne v₁ fun e => ?_⟩
  · rw [← e, fringe, cos_pi] at d₀
    norm_num at d₀
  · rw [e, fringe, cos_two_pi] at d₁
    norm_num at d₁

/-- The cubic phase of `probe_later_fit` lies strictly between `11π` and `12π`. -/
theorem later_strict {W : ℝ} (w₀ : 11*π ≤ W) (w₁ : W ≤ 12*π) (d₀ : 580/625 ≤ fringe (24/25) W)
    (d₁ : fringe (24/25) W ≤ 617/625) : 11*π < W ∧ W < 12*π := by
  refine ⟨lt_of_le_of_ne w₀ fun e => ?_, lt_of_le_of_ne w₁ fun e => ?_⟩
  · rw [← e, fringe, show 11*π = ((5:ℕ):ℝ)*(2*π) + π by push_cast; ring,
      cos_nat_mul_two_pi_add_pi] at d₀
    norm_num at d₀
  · rw [e, fringe, show 12*π = ((6:ℕ):ℝ)*(2*π) by push_cast; ring, cos_nat_mul_two_pi] at d₁
    norm_num at d₁

/-- Counted returns against a phase strictly between `π` and `2π`. If the matter
return equals one at some moment of `(0, t]`, the matter phase at `t` exceeds
`V`. If it never equals its minimum `529/625` there, the phase is below `V`. -/
theorem count_second {C : History} {f g : ℝ → Spin} {t V : ℝ} (r : probe.Motion C f g)
    (u : t ∈ C.D) (t₀ : 0 ≤ t) (s₀ : π < V) (s₁ : V < 2*π) :
    ((∃ y ∈ Ioc 0 t, probe.matter.transition (f y) = 1) → V < 3/4*C.τ t) ∧
    ((∀ y ∈ Ioc 0 t, probe.matter.transition (f y) ≠ 529/625) → 3/4*C.τ t < V) := by
  have π₀ := pi_pos
  obtain ⟨φc, φm, φ0, mat⟩ := probe_matter_phase r u
  refine ⟨fun one => ?_, fun nomin => ?_⟩
  · obtain ⟨y, hy, ey⟩ := one
    have lb : 2*π*([y] : List ℝ).length ≤ 3/4*C.τ t :=
      count_lower t₀ φm φ0.symm.le (List.pairwise_singleton _ _) (fun z hz => by
        rw [List.mem_singleton] at hz
        rw [hz]
        refine ⟨hy, ?_⟩
        have m := mat y (Ioc_subset_Icc_self hy)
        rw [ey] at m
        show cos (3/4*C.τ y) = 1
        linarith)
    rw [List.length_singleton, Nat.cast_one, mul_one] at lb
    linarith
  · have ub : 3/4*C.τ t + π < 2*π*(([] : List ℝ).length + 1) :=
      count_upper (φ := fun y => 3/4*C.τ y + π) t₀ (φc.add continuousOn_const)
        (by show 3/4*C.τ 0 + π < 2*π; linarith [φ0])
        (fun y hy c => absurd (by
          have m := mat y (Ioc_subset_Icc_self hy)
          have c' : cos (3/4*C.τ y + π) = 1 := c
          rw [cos_add_pi] at c'
          rw [m, show cos (3/4*C.τ y) = -1 by linarith]
          norm_num) (nomin y hy))
    rw [List.length_nil, Nat.cast_zero, zero_add, mul_one] at ub
    linarith

/-- Counted returns against a phase strictly between `11π` and `12π`. If the
matter return equals one at six increasing moments of `(0, w]`, the matter phase
at `w` exceeds `W`. If every moment of `(0, w]` where it equals its minimum
`529/625` is among five, the phase is below `W`. -/
theorem count_later {C : History} {f g : ℝ → Spin} {w W : ℝ} (r : probe.Motion C f g)
    (uw : w ∈ C.D) (w₀ : 0 ≤ w) (s₀ : 11*π < W) (s₁ : W < 12*π) :
    (∀ l : List ℝ, l.Pairwise (· < ·) → 6 ≤ l.length →
      (∀ y ∈ l, y ∈ Ioc 0 w ∧ probe.matter.transition (f y) = 1) → W < 3/4*C.τ w) ∧
    (∀ l : List ℝ, l.length ≤ 5 →
      (∀ y ∈ Ioc 0 w, probe.matter.transition (f y) = 529/625 → y ∈ l) → 3/4*C.τ w < W) := by
  have π₀ := pi_pos
  obtain ⟨φc, φm, φ0, mat⟩ := probe_matter_phase r uw
  refine ⟨fun l sorted six ones => ?_, fun l five lows => ?_⟩
  · have lb : 2*π*l.length ≤ 3/4*C.τ w :=
      count_lower w₀ φm φ0.symm.le sorted (fun y hy => ⟨(ones y hy).1, by
        have m := mat y (Ioc_subset_Icc_self (ones y hy).1)
        rw [(ones y hy).2] at m
        show cos (3/4*C.τ y) = 1
        linarith⟩)
    have six' : (6:ℝ) ≤ l.length := by exact_mod_cast six
    nlinarith
  · have ub : 3/4*C.τ w + π < 2*π*(l.length + 1) :=
      count_upper (φ := fun y => 3/4*C.τ y + π) w₀ (φc.add continuousOn_const)
        (by show 3/4*C.τ 0 + π < 2*π; linarith [φ0])
        (fun y hy c => lows y hy (by
          have m := mat y (Ioc_subset_Icc_self hy)
          have c' : cos (3/4*C.τ y + π) = 1 := c
          rw [cos_add_pi] at c'
          rw [m, show cos (3/4*C.τ y) = -1 by linarith]
          norm_num))
    have five' : (l.length:ℝ) ≤ 5 := by exact_mod_cast five
    nlinarith

/-- Counted returns at the second event, in flat space. Under any natural
response, take the half cycles at the first event and the light half cycle at
the second event `t` of `probe_margin`, with the three inputs within `1/1000`,
but nothing about the matter phase at `t`. If the matter return equals one at
some moment of `(0, t]`, then `Λ > 0`. If it never equals its minimum `529/625`
on `(0, t]`, then `Λ < 0`. -/
theorem probe_count {T : Natural} {Λ κ : ℝ} {C : History} {f g : ℝ → Spin} {s t : ℝ}
    (e : T.Represents Λ κ) (r : probe.Coupled T C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π)
    (L : |probe.light.transition (g s) - 499/625| ≤ 1/1000)
    (M : |probe.matter.transition (f s) - 577/625| ≤ 1/1000)
    (N : |probe.light.transition (g t) - 247/625| ≤ 1/1000) :
    ((∃ y ∈ Ioc 0 t, probe.matter.transition (f y) = 1) → 0 < Λ) ∧
    ((∀ y ∈ Ioc 0 t, probe.matter.transition (f y) ≠ 529/625) → Λ < 0) := by
  obtain ⟨h, hpos, fit, st, v₀, v₁, d⟩ := probe_fit r.toMotion us l₀ l₁ m₁ u b₀ b₁ L M N
  obtain ⟨s₀, s₁⟩ := second_strict v₀ v₁ d
  have V := r.vacuum e hpos.le us u l₀ st fit
  have tpos : 0 ≤ t := (C.light_increases.le_iff_le C.launch u).mp (by rw [C.light0]; exact b₀)
  obtain ⟨A, B⟩ := count_second r.toMotion u tpos s₀ s₁
  refine ⟨fun one => ?_, fun nomin => ?_⟩
  · have ahead := A one
    by_contra! hΛ
    rcases hΛ.lt_or_eq with n | z
    · linarith [V.2 n]
    · subst z
      linarith [r.cubic e hpos us u l₀ fit]
  · have behind := B nomin
    by_contra! hΛ
    rcases hΛ.lt_or_eq with p | z
    · linarith [V.1 p]
    · subst z
      linarith [r.cubic e hpos us u l₀ fit]

/-- Counted returns at the second event, in a curved space. Under any natural
response in a space of curvature `k`, with the inputs of `probe_count`, a return
of the matter return to one on `(0, t]` gives `Λ > 0` or `k < 0`, and no minimum
on `(0, t]` gives `Λ < 0` or `k > 0`. -/
theorem probe_curved_count {T : Natural} {Λ κ k : ℝ} {C : History} {f g : ℝ → Spin} {s t : ℝ}
    (e : T.Represents Λ κ) (r : probe.Curved k T C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π)
    (L : |probe.light.transition (g s) - 499/625| ≤ 1/1000)
    (M : |probe.matter.transition (f s) - 577/625| ≤ 1/1000)
    (N : |probe.light.transition (g t) - 247/625| ≤ 1/1000) :
    ((∃ y ∈ Ioc 0 t, probe.matter.transition (f y) = 1) → 0 < Λ ∨ k < 0) ∧
    ((∀ y ∈ Ioc 0 t, probe.matter.transition (f y) ≠ 529/625) → Λ < 0 ∨ 0 < k) := by
  obtain ⟨h, hpos, fit, st, v₀, v₁, d⟩ := probe_fit r.toMotion us l₀ l₁ m₁ u b₀ b₁ L M N
  obtain ⟨s₀, s₁⟩ := second_strict v₀ v₁ d
  have V := r.departure e hpos.le us u l₀ st fit
  have tpos : 0 ≤ t := (C.light_increases.le_iff_le C.launch u).mp (by rw [C.light0]; exact b₀)
  obtain ⟨A, B⟩ := count_second r.toMotion u tpos s₀ s₁
  refine ⟨fun one => ?_, fun nomin => ?_⟩
  · have ahead := A one
    by_contra! c
    obtain ⟨hΛ, hk⟩ := c
    by_cases z : Λ = 0 ∧ k = 0
    · obtain ⟨z₁, z₂⟩ := z
      subst z₂
      have := (probe_count e r.flat us l₀ l₁ m₁ u b₀ b₁ L M N).1 one
      linarith
    · have q := V.2 hΛ hk (by
        by_contra! o
        exact z ⟨le_antisymm hΛ o.1, le_antisymm o.2 hk⟩)
      linarith
  · have behind := B nomin
    by_contra! c
    obtain ⟨hΛ, hk⟩ := c
    by_cases z : Λ = 0 ∧ k = 0
    · obtain ⟨z₁, z₂⟩ := z
      subst z₂
      have := (probe_count e r.flat us l₀ l₁ m₁ u b₀ b₁ L M N).2 nomin
      linarith
    · have q := V.1 hΛ hk (by
        by_contra! o
        exact z ⟨le_antisymm o.1 hΛ, le_antisymm hk o.2⟩)
      linarith

/-- The sign of the curvature from counts at the second event. Under the
calibrated response, with the inputs of `probe_count`, a return to one on
`(0, t]` shows `k < 0`, and no minimum on `(0, t]` shows `k > 0`. -/
theorem probe_open_count {T : Natural} {κ k : ℝ} {C : History} {f g : ℝ → Spin} {s t : ℝ}
    (v : Calibrated T κ) (r : probe.Curved k T C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π)
    (L : |probe.light.transition (g s) - 499/625| ≤ 1/1000)
    (M : |probe.matter.transition (f s) - 577/625| ≤ 1/1000)
    (N : |probe.light.transition (g t) - 247/625| ≤ 1/1000) :
    ((∃ y ∈ Ioc 0 t, probe.matter.transition (f y) = 1) → k < 0) ∧
    ((∀ y ∈ Ioc 0 t, probe.matter.transition (f y) ≠ 529/625) → 0 < k) := by
  have e : T.Represents 0 κ := (T.represents_iff 0 κ).mpr ⟨v.scale,by rw [v.flat,mul_zero]⟩
  obtain ⟨a, b⟩ := probe_curved_count e r us l₀ l₁ m₁ u b₀ b₁ L M N
  exact ⟨fun one => (a one).resolve_left (lt_irrefl 0),
    fun nomin => (b nomin).resolve_left (lt_irrefl 0)⟩

/-- Counted returns at the later event, in flat space. Under any natural
response, take the half cycles at the second event and the light half cycle at
`w` of `probe_later_margin`, with the three inputs within `1/1000`, but nothing
about the matter phase at `w`. If the matter return equals one at six
increasing moments of `(0, w]`, then `Λ > 0`. If every moment of `(0, w]` where
it equals its minimum `529/625` is among five, then `Λ < 0`. -/
theorem probe_later_count {T : Natural} {Λ κ : ℝ} {C : History} {f g : ℝ → Spin} {t w : ℝ}
    (e : T.Represents Λ κ) (r : probe.Coupled T C f g)
    (ut : t ∈ C.D) (a₀ : 0 ≤ C.η t) (a₁ : C.η t ≤ π) (n₀ : 4*π/3 ≤ C.τ t) (n₁ : C.τ t ≤ 8*π/3)
    (uw : w ∈ C.D) (c₀ : π ≤ C.η w) (c₁ : C.η w ≤ 2*π)
    (N : |probe.light.transition (g t) - 247/625| ≤ 1/1000)
    (O : |probe.matter.transition (f t) - 601/625| ≤ 1/1000)
    (Q : |probe.light.transition (g w) - 499/625| ≤ 1/1000) :
    (∀ l : List ℝ, l.Pairwise (· < ·) → 6 ≤ l.length →
      (∀ y ∈ l, y ∈ Ioc 0 w ∧ probe.matter.transition (f y) = 1) → 0 < Λ) ∧
    (∀ l : List ℝ, l.length ≤ 5 →
      (∀ y ∈ Ioc 0 w, probe.matter.transition (f y) = 529/625 → y ∈ l) → Λ < 0) := by
  obtain ⟨h, hpos, fit, x₀, tw, w₀, w₁, d₀, d₁⟩ :=
    probe_later_fit r.toMotion ut a₀ a₁ n₀ n₁ uw c₀ c₁ N O Q
  obtain ⟨s₀, s₁⟩ := later_strict w₀ w₁ d₀ d₁
  have V := r.vacuum e hpos.le ut uw x₀ tw fit
  have wpos : 0 ≤ w := (C.light_increases.le_iff_le C.launch uw).mp
    (by rw [C.light0]; linarith [pi_pos])
  obtain ⟨A, B⟩ := count_later r.toMotion uw wpos s₀ s₁
  refine ⟨fun l sorted six ones => ?_, fun l five lows => ?_⟩
  · have ahead := A l sorted six ones
    by_contra! hΛ
    rcases hΛ.lt_or_eq with n | z
    · linarith [V.2 n]
    · subst z
      linarith [r.cubic e hpos ut uw x₀ fit]
  · have behind := B l five lows
    by_contra! hΛ
    rcases hΛ.lt_or_eq with p | z
    · linarith [V.1 p]
    · subst z
      linarith [r.cubic e hpos ut uw x₀ fit]

/-- Counted returns at the later event, in a curved space. Under any natural
response in a space of curvature `k`, with the inputs of `probe_later_count`,
six returns of the matter return to one on `(0, w]` give `Λ > 0` or `k < 0`,
and at most five minima on `(0, w]` give `Λ < 0` or `k > 0`. -/
theorem probe_later_curved_count {T : Natural} {Λ κ k : ℝ} {C : History} {f g : ℝ → Spin}
    {t w : ℝ} (e : T.Represents Λ κ) (r : probe.Curved k T C f g)
    (ut : t ∈ C.D) (a₀ : 0 ≤ C.η t) (a₁ : C.η t ≤ π) (n₀ : 4*π/3 ≤ C.τ t) (n₁ : C.τ t ≤ 8*π/3)
    (uw : w ∈ C.D) (c₀ : π ≤ C.η w) (c₁ : C.η w ≤ 2*π)
    (N : |probe.light.transition (g t) - 247/625| ≤ 1/1000)
    (O : |probe.matter.transition (f t) - 601/625| ≤ 1/1000)
    (Q : |probe.light.transition (g w) - 499/625| ≤ 1/1000) :
    (∀ l : List ℝ, l.Pairwise (· < ·) → 6 ≤ l.length →
      (∀ y ∈ l, y ∈ Ioc 0 w ∧ probe.matter.transition (f y) = 1) → 0 < Λ ∨ k < 0) ∧
    (∀ l : List ℝ, l.length ≤ 5 →
      (∀ y ∈ Ioc 0 w, probe.matter.transition (f y) = 529/625 → y ∈ l) → Λ < 0 ∨ 0 < k) := by
  obtain ⟨h, hpos, fit, x₀, tw, w₀, w₁, d₀, d₁⟩ :=
    probe_later_fit r.toMotion ut a₀ a₁ n₀ n₁ uw c₀ c₁ N O Q
  obtain ⟨s₀, s₁⟩ := later_strict w₀ w₁ d₀ d₁
  have V := r.departure e hpos.le ut uw x₀ tw fit
  have wpos : 0 ≤ w := (C.light_increases.le_iff_le C.launch uw).mp
    (by rw [C.light0]; linarith [pi_pos])
  obtain ⟨A, B⟩ := count_later r.toMotion uw wpos s₀ s₁
  refine ⟨fun l sorted six ones => ?_, fun l five lows => ?_⟩
  · have ahead := A l sorted six ones
    by_contra! c
    obtain ⟨hΛ, hk⟩ := c
    by_cases z : Λ = 0 ∧ k = 0
    · obtain ⟨z₁, z₂⟩ := z
      subst z₂
      have := (probe_later_count e r.flat ut a₀ a₁ n₀ n₁ uw c₀ c₁ N O Q).1 l sorted six ones
      linarith
    · have q := V.2 hΛ hk (by
        by_contra! o
        exact z ⟨le_antisymm hΛ o.1, le_antisymm o.2 hk⟩)
      linarith
  · have behind := B l five lows
    by_contra! c
    obtain ⟨hΛ, hk⟩ := c
    by_cases z : Λ = 0 ∧ k = 0
    · obtain ⟨z₁, z₂⟩ := z
      subst z₂
      have := (probe_later_count e r.flat ut a₀ a₁ n₀ n₁ uw c₀ c₁ N O Q).2 l five lows
      linarith
    · have q := V.1 hΛ hk (by
        by_contra! o
        exact z ⟨le_antisymm o.1 hΛ, le_antisymm hk o.2⟩)
      linarith

/-- The sign of the curvature from counts at the later event. Under the
calibrated response, with the inputs of `probe_later_count`, six returns to one
on `(0, w]` show `k < 0`, and at most five minima on `(0, w]` show `k > 0`. -/
theorem probe_later_open_count {T : Natural} {κ k : ℝ} {C : History} {f g : ℝ → Spin}
    {t w : ℝ} (v : Calibrated T κ) (r : probe.Curved k T C f g)
    (ut : t ∈ C.D) (a₀ : 0 ≤ C.η t) (a₁ : C.η t ≤ π) (n₀ : 4*π/3 ≤ C.τ t) (n₁ : C.τ t ≤ 8*π/3)
    (uw : w ∈ C.D) (c₀ : π ≤ C.η w) (c₁ : C.η w ≤ 2*π)
    (N : |probe.light.transition (g t) - 247/625| ≤ 1/1000)
    (O : |probe.matter.transition (f t) - 601/625| ≤ 1/1000)
    (Q : |probe.light.transition (g w) - 499/625| ≤ 1/1000) :
    (∀ l : List ℝ, l.Pairwise (· < ·) → 6 ≤ l.length →
      (∀ y ∈ l, y ∈ Ioc 0 w ∧ probe.matter.transition (f y) = 1) → k < 0) ∧
    (∀ l : List ℝ, l.length ≤ 5 →
      (∀ y ∈ Ioc 0 w, probe.matter.transition (f y) = 529/625 → y ∈ l) → 0 < k) := by
  have e : T.Represents 0 κ := (T.represents_iff 0 κ).mpr ⟨v.scale,by rw [v.flat,mul_zero]⟩
  obtain ⟨a, b⟩ := probe_later_curved_count e r ut a₀ a₁ n₀ n₁ uw c₀ c₁ N O Q
  exact ⟨fun l sorted six ones => (a l sorted six ones).resolve_left (lt_irrefl 0),
    fun l five lows => (b l five lows).resolve_left (lt_irrefl 0)⟩

/-- The fine reading with counted returns. Take the inputs of
`probe_later_curved_count`. If every moment of `(0, w]` where the matter return
equals one is among five, and it equals its minimum `529/625` at six increasing
moments of `(0, w]`, then the matter phase at `w` lies between `11π` and `12π`,
and the thresholds of `probe_later_curved_margin` apply. -/
theorem probe_later_counted_margin {T : Natural} {Λ κ k : ℝ} {C : History} {f g : ℝ → Spin}
    {t w : ℝ} (e : T.Represents Λ κ) (r : probe.Curved k T C f g)
    (ut : t ∈ C.D) (a₀ : 0 ≤ C.η t) (a₁ : C.η t ≤ π) (n₀ : 4*π/3 ≤ C.τ t) (n₁ : C.τ t ≤ 8*π/3)
    (uw : w ∈ C.D) (c₀ : π ≤ C.η w) (c₁ : C.η w ≤ 2*π)
    (N : |probe.light.transition (g t) - 247/625| ≤ 1/1000)
    (O : |probe.matter.transition (f t) - 601/625| ≤ 1/1000)
    (Q : |probe.light.transition (g w) - 499/625| ≤ 1/1000)
    {ones lows : List ℝ} (o₅ : ones.length ≤ 5)
    (o : ∀ y ∈ Ioc 0 w, probe.matter.transition (f y) = 1 → y ∈ ones)
    (sorted : lows.Pairwise (· < ·)) (m₆ : 6 ≤ lows.length)
    (m : ∀ y ∈ lows, y ∈ Ioc 0 w ∧ probe.matter.transition (f y) = 529/625) :
    (617/625 < probe.matter.transition (f w) → 0 < Λ ∨ k < 0) ∧
      (probe.matter.transition (f w) < 580/625 → Λ < 0 ∨ 0 < k) := by
  have π₀ := pi_pos
  obtain ⟨φc, φm, φ0, mat⟩ := probe_matter_phase r.toMotion uw
  have wpos : 0 ≤ w := (C.light_increases.le_iff_le C.launch uw).mp
    (by rw [C.light0]; linarith)
  have ub : 3/4*C.τ w < 2*π*(ones.length + 1) :=
    count_upper wpos φc (by show 3/4*C.τ 0 < 2*π; linarith [φ0])
      (fun y hy c => o y hy (by
        have m' := mat y (Ioc_subset_Icc_self hy)
        have c' : cos (3/4*C.τ y) = 1 := c
        rw [m', c']
        norm_num))
  have lb : 2*π*lows.length ≤ 3/4*C.τ w + π :=
    count_lower (φ := fun y => 3/4*C.τ y + π) wpos
      (by
        intro a ha b hb ab
        have q : 3/4*C.τ a < 3/4*C.τ b := φm ha hb ab
        show 3/4*C.τ a + π < 3/4*C.τ b + π
        linarith)
      (by show 0 ≤ 3/4*C.τ 0 + π; linarith [φ0]) sorted
      (fun y hy => ⟨(m y hy).1, by
        have m' := mat y (Ioc_subset_Icc_self (m y hy).1)
        rw [(m y hy).2] at m'
        show cos (3/4*C.τ y + π) = 1
        rw [cos_add_pi]
        linarith⟩)
  have o' : (ones.length:ℝ) ≤ 5 := by exact_mod_cast o₅
  have m'' : (6:ℝ) ≤ lows.length := by exact_mod_cast m₆
  exact probe_later_curved_margin e r ut a₀ a₁ n₀ n₁ uw c₀ c₁ (by nlinarith) (by nlinarith) N O Q

end
end Theory.EventGeometry.Feedback
