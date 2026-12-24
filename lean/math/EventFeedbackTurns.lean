import math.EventFeedbackLater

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

end
end Theory.EventGeometry.Feedback
