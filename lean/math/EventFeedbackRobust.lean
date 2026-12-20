import math.EventFeedbackSign

/-!
# The fourth return with an unknown vacuum term and curvature

Three readings predict the fourth return `601/625` when the response is
calibrated and space is flat. This file shows that the prediction barely
moves when the vacuum term and the curvature are unknown but small. The
brackets of `probe_region`, and in flat space those of `probe_interval`, keep
the gap `D₂ = τ_t/π - 20/9` within `3/100`. The matter phase at the second
event then stays within `9π/400` of `5π/3`, and the return within `7/1250` of
`601/625`. A fixed background forecasts `577/625` from the same light return.

The ranges `|Λ|π² ≤ 1/30` and `|k|π² ≤ 1/3` are assumptions of the proofs.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set

open Lovelock

/-- A matter phase within `9π/400` of `5π/3` returns within `7/1250` of `601/625`. -/
theorem probe_band {z : ℝ} (h : |z - 5*π/3| ≤ π*(9/400)) :
    |fringe (24/25) z - 601/625| ≤ 7/1250 := by
  have p₁ := pi_lt_d2
  have c₅ : cos (5*π/3) = 1/2 := by
    rw [show 5*π/3 = -(π/3)+2*π by ring,cos_add_two_pi,cos_neg,cos_pi_div_three]
  have d := (abs_cos_sub_cos_le z (5*π/3)).trans h
  rw [c₅] at d
  obtain ⟨d₀,d₁⟩ := abs_le.mp d
  unfold fringe
  rw [abs_le]
  constructor <;> linarith

/-- The fourth return barely moves with a small vacuum term and curvature.
Under any natural response with `|Λ|π² ≤ 1/30`, in a space of curvature `k`
with `|k|π² ≤ 1/3`, take the readings of `probe_window`, with the matter phase
at the second event on its second half cycle. Then the fourth return lies
within `7/1250` of `601/625`. -/
theorem probe_robust {T : Natural} {Λ κ k : ℝ} {C : History} {f g : ℝ → Spin} {s t w : ℝ}
    (e : T.Represents Λ κ) (r : probe.Curved k T C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π) (n₀ : 4*π/3 ≤ C.τ t) (n₁ : C.τ t ≤ 8*π/3)
    (uw : w ∈ C.D) (c₀ : 0 ≤ C.η w) (c₁ : C.η w ≤ π)
    (L : probe.light.transition (g s) = 499/625) (M : probe.matter.transition (f s) = 577/625)
    (N : probe.light.transition (g t) = 247/625) (O : probe.light.transition (g w) = 121/625)
    (small : |Λ| * π^2 ≤ 1/30) (bent : |k| * π^2 ≤ 1/3) :
    |probe.matter.transition (f t) - 601/625| ≤ 7/1250 := by
  have π₀ := pi_pos
  have π₂ : 0 < π^2 := by positivity
  have m₃ : probe.m = 3/4 := rfl
  have Lb : |Λ*π^2| ≤ 1/30 := by rw [abs_mul, abs_of_pos π₂]; exact small
  have kb : |k*π^2| ≤ 1/3 := by rw [abs_mul, abs_of_pos π₂]; exact bent
  have D : (-(3/100) < C.τ t/π - 20/9 ∧ C.τ t/π - 20/9 < 3/100) ∨
      probe.matter.transition (f t) = 601/625 := by
    rcases lt_trichotomy k 0 with kn | rfl | kp
    · left
      obtain ⟨-, -, R₃, R₄⟩ :=
        probe_region e r us l₀ l₁ m₁ u b₀ b₁ n₁ uw c₀ c₁ L M N O small bent
      rcases le_total 0 Λ with Λp | Λn
      · obtain ⟨h₁, h₂, -, -⟩ := R₃ Λp kn
        constructor <;> linarith [mul_nonneg Λp π₂.le, mul_neg_of_neg_of_pos kn π₂,
          (abs_le.mp Lb).2, (abs_le.mp kb).1]
      · obtain ⟨h₁, h₂, -, -⟩ := R₄ Λn kn
        constructor <;> linarith [mul_nonpos_of_nonpos_of_nonneg Λn π₂.le,
          mul_neg_of_neg_of_pos kn π₂, (abs_le.mp Lb).1, (abs_le.mp kb).1]
    · -- In flat space the interval module bounds the gap.
      have rf := r.flat
      rcases lt_trichotomy Λ 0 with Λn | rfl | Λp
      · left
        obtain ⟨-, I⟩ := probe_interval e rf us l₀ l₁ m₁ u b₀ b₁ n₁ L M N (by linarith)
        obtain ⟨h₁, h₂⟩ := I Λn
        constructor <;> linarith [mul_neg_of_neg_of_pos Λn π₂, (abs_le.mp Lb).1]
      · exact Or.inr ((probe_vacuum e rf us l₀ l₁ m₁ u b₀ b₁ n₀ n₁ L M N).2.1.mp rfl)
      · left
        obtain ⟨I, -⟩ := probe_interval e rf us l₀ l₁ m₁ u b₀ b₁ n₁ L M N (by linarith)
        obtain ⟨h₁, h₂⟩ := I Λp
        constructor <;> linarith [mul_pos Λp π₂, (abs_le.mp Lb).2]
    · left
      obtain ⟨R₁, R₂, -, -⟩ :=
        probe_region e r us l₀ l₁ m₁ u b₀ b₁ n₁ uw c₀ c₁ L M N O small bent
      rcases le_total 0 Λ with Λp | Λn
      · obtain ⟨h₁, h₂, -, -⟩ := R₁ Λp kp
        constructor <;> linarith [mul_nonneg Λp π₂.le, mul_pos kp π₂,
          (abs_le.mp Lb).2, (abs_le.mp kb).2]
      · obtain ⟨h₁, h₂, -, -⟩ := R₂ Λn kp
        constructor <;> linarith [mul_nonpos_of_nonpos_of_nonneg Λn π₂.le, mul_pos kp π₂,
          (abs_le.mp Lb).1, (abs_le.mp kb).2]
  rcases D with ⟨d₀, d₁⟩ | h
  · rw [(r.toMotion.probabilities u).1, probe_values.1, m₃]
    apply probe_band
    have q := mul_div_cancel₀ (C.τ t) π₀.ne'
    rw [show 3/4*C.τ t - 5*π/3 = π*(3/4*(C.τ t/π) - 5/3) by linear_combination (-3/4:ℝ)*q,
      abs_mul, abs_of_pos π₀]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) π₀.le
  · rw [h, sub_self, abs_zero]
    norm_num

end
end Theory.EventGeometry.Feedback
