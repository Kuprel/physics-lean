import math.EventFeedbackWindow
import physics.EventFeedbackInterval
import physics.EventFeedbackSeparate

/-!
# The fourth return bounds the sixth

`EventFeedbackInterval` bounds the vacuum term by the fourth return of the
example. This file carries the same method to the third event, where light time
is `π`, and compares the two gaps in flat space.

Write `D₂ = τ_t/π - 20/9` and `D₃ = τ_w/π - 5` for the gaps between proper time
at the second and third events, in units of `π`, and the calibrated forecasts.
Suppose `0 < |Λ|π² ≤ 1/20`. Then

* `23Λπ²/5 < D₃ < 109Λπ²/20` when `Λ > 0`;
* `24Λπ²/5 < D₃ < 43Λπ²/10` when `Λ < 0`;
* the ratio `D₃/D₂` lies strictly between `21/2` and `29/2`.

So in flat space the fourth return predicts the sixth to within this window.
Under any natural response in a space of curvature `k`, a pair of returns whose
ratio falls outside the window shows `k ≠ 0`.

The proof reuses the barriers of `EventFeedbackInterval` that hold on any
stretch: the floor when `Λ > 0` and the roof when `Λ < 0`. Two new barriers
reach the third event. The roof when `Λ > 0` is certified on a mesh of 35 nodes.
The floor when `Λ < 0` has second derivative exactly `9 - p³/30`, where `p` is
the roof, so it needs no mesh.

The range `|Λ|π² ≤ 1/20` is an assumption of the proof.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set

open Lovelock

/-! ## The example -/

/-- Under any natural response with `|Λ|π² ≤ 1/20`, add a light return of
`121/625` at a third event to the readings of `probe_interval`. Then, with
`D₂ = τ_t/π - 20/9` and `D₃ = τ_w/π - 5`, `D₃` lies strictly between `23Λπ²/5`
and `109Λπ²/20` when `Λ > 0`, and strictly between `24Λπ²/5` and `43Λπ²/10` when
`Λ < 0`. Unless `Λ = 0`, `D₂` is nonzero and `D₃/D₂` lies strictly between
`21/2` and `29/2`. -/
theorem probe_window {T : Natural} {Λ κ : ℝ} {C : History} {f g : ℝ → Spin} {s t w : ℝ}
    (e : T.Represents Λ κ) (r : probe.Coupled T C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π) (n₁ : C.τ t ≤ 8*π/3)
    (uw : w ∈ C.D) (c₀ : 0 ≤ C.η w) (c₁ : C.η w ≤ π)
    (L : probe.light.transition (g s) = 499/625) (M : probe.matter.transition (f s) = 577/625)
    (N : probe.light.transition (g t) = 247/625) (O : probe.light.transition (g w) = 121/625)
    (small : |Λ| * π^2 ≤ 1/20) :
    (0 < Λ → 23/5*(Λ*π^2) < C.τ w/π - 5 ∧ C.τ w/π - 5 < 109/20*(Λ*π^2)) ∧
    (Λ < 0 → 24/5*(Λ*π^2) < C.τ w/π - 5 ∧ C.τ w/π - 5 < 43/10*(Λ*π^2)) ∧
    (Λ ≠ 0 → C.τ t/π - 20/9 ≠ 0 ∧ 21/2 < (C.τ w/π - 5)/(C.τ t/π - 20/9) ∧
      (C.τ w/π - 5)/(C.τ t/π - 20/9) < 29/2) := by
  have π₀ := pi_pos
  obtain ⟨ηs, τs, ηt⟩ := probe_events r.toMotion us l₀ l₁ m₁ u b₀ b₁ L M N
  have ηw := probe_third r.toMotion uw c₀ c₁ O
  have s₀ : 0 < s := (C.light_increases.lt_iff_lt C.launch us).mp (by rw [C.light0]; exact l₀)
  have st : s < t := (C.light_increases.lt_iff_lt us u).mp (by rw [ηs, ηt]; linarith)
  have tw : t < w := (C.light_increases.lt_iff_lt u uw).mp (by rw [ηt, ηw]; linarith)
  have U := probe_light_units e r uw
  have hs : s ∈ Icc 0 w := ⟨s₀.le, (st.trans tw).le⟩
  have ht : t ∈ Icc 0 w := ⟨(s₀.trans st).le, tw.le⟩
  have Xs : C.η s/π = 1/3 := by rw [ηs, div_eq_iff π₀.ne']; ring
  have Ts : C.τ s/π = 2/3 := by rw [τs, div_eq_iff π₀.ne']; ring
  have Xt : C.η t/π = 2/3 := by rw [ηt, div_eq_iff π₀.ne']; ring
  have Tt : C.τ t/π ≤ 8/3 := by rw [div_le_iff₀ π₀]; linarith
  have Xw : C.η w/π = 1 := by rw [ηw, div_self π₀.ne']
  have π₂ : 0 < π^2 := by positivity
  obtain ⟨pos, neg⟩ := probe_interval e r us l₀ l₁ m₁ u b₀ b₁ n₁ L M N (by linarith)
  have late_pos : 0 < Λ → 23/5*(Λ*π^2) < C.τ w/π - 5 ∧ C.τ w/π - 5 < 109/20*(Λ*π^2) := by
    intro p
    rw [abs_of_pos p] at small
    exact U.above_late hs Xs Ts Xw (mul_pos p π₂) small
  have late_neg : Λ < 0 → 24/5*(Λ*π^2) < C.τ w/π - 5 ∧ C.τ w/π - 5 < 43/10*(Λ*π^2) := by
    intro p
    rw [abs_of_neg p] at small
    exact U.below_late hs Xs Ts ht Xt Tt Xw (mul_neg_of_neg_of_pos p π₂) (by linarith)
  refine ⟨late_pos, late_neg, fun Λ₀ => ?_⟩
  rcases Λ₀.lt_or_gt with p | p
  · obtain ⟨h₁, h₂⟩ := neg p
    obtain ⟨k₁, k₂⟩ := late_neg p
    have q := mul_neg_of_neg_of_pos p π₂
    have D₀ : C.τ t/π - 20/9 < 0 := by linarith
    refine ⟨D₀.ne, ?_, ?_⟩
    · rw [lt_div_iff_of_neg D₀]
      linarith
    · rw [div_lt_iff_of_neg D₀]
      linarith
  · obtain ⟨h₁, h₂⟩ := pos p
    obtain ⟨k₁, k₂⟩ := late_pos p
    have q := mul_pos p π₂
    have D₀ : 0 < C.τ t/π - 20/9 := by linarith
    refine ⟨D₀.ne', ?_, ?_⟩
    · rw [lt_div_iff₀ D₀]
      linarith
    · rw [div_lt_iff₀ D₀]
      linarith

/-- The window is a test of flatness. Under any natural response with
`|Λ|π² ≤ 1/20`, in a space of curvature `k`, take the readings of
`probe_window` with the matter phase at the second event in its second half
cycle. If `D₂ = τ_t/π - 20/9` is nonzero and `D₃/D₂` lies outside the open
window from `21/2` to `29/2`, then `k ≠ 0`. -/
theorem probe_detects {T : Natural} {Λ κ k : ℝ} {C : History} {f g : ℝ → Spin} {s t w : ℝ}
    (e : T.Represents Λ κ) (r : probe.Curved k T C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π) (n₀ : 4*π/3 ≤ C.τ t) (n₁ : C.τ t ≤ 8*π/3)
    (uw : w ∈ C.D) (c₀ : 0 ≤ C.η w) (c₁ : C.η w ≤ π)
    (L : probe.light.transition (g s) = 499/625) (M : probe.matter.transition (f s) = 577/625)
    (N : probe.light.transition (g t) = 247/625) (O : probe.light.transition (g w) = 121/625)
    (small : |Λ| * π^2 ≤ 1/20) (D₀ : C.τ t/π - 20/9 ≠ 0)
    (out : (C.τ w/π - 5)/(C.τ t/π - 20/9) ≤ 21/2 ∨
      29/2 ≤ (C.τ w/π - 5)/(C.τ t/π - 20/9)) : k ≠ 0 := by
  have π₀ := pi_pos
  rintro rfl
  have rf := r.flat
  have Λ₀ : Λ ≠ 0 := by
    intro z
    have h₂ := ((probe_vacuum e rf us l₀ l₁ m₁ u b₀ b₁ n₀ n₁ L M N).2.1).mp z
    have O₂ := probe_order rf.toMotion u n₀ n₁
    have τt : C.τ t = 20*π/9 := by
      rcases lt_trichotomy (C.τ t) (20*π/9) with h | h | h
      · exact absurd h₂ (O₂.2 h).ne
      · exact h
      · exact absurd h₂ (O₂.1 h).ne'
    apply D₀
    rw [sub_eq_zero, div_eq_iff π₀.ne', τt]
    ring
  obtain ⟨-, -, h⟩ := probe_window e rf us l₀ l₁ m₁ u b₀ b₁ n₁ uw c₀ c₁ L M N O small
  obtain ⟨-, h₁, h₂⟩ := h Λ₀
  rcases out with o | o <;> linarith

end
end Theory.EventGeometry.Feedback
