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

end
end Theory.EventGeometry.Feedback
