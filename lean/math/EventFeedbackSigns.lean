import math.EventFeedbackSingle

/-!
# The signs of both constants

`probe_sign` reads the sign of the curvature from the side of the window from
`21/2` to `29/2` on which the ratio `D₃/D₂` falls, where `D₂ = τ_t/π - 20/9`
and `D₃ = τ_w/π - 5`. This file proves the same for the vacuum term with a
second window from `59/10` to `32/5`. Below it the vacuum term and `D₂` have
opposite signs, and above it the same sign. Outside the two windows the ratio
and the sign of `D₂` therefore give the signs of both constants.

The ranges `|Λ|π² ≤ 1/30` and `|k|π² ≤ 1/3` are assumptions of the proofs.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set

open Lovelock

/-- A ratio test for the sign of `c`. If the ratio `D₃/D₂` stays above `lo`
and below `hi` on the sides that the sign of `c` allows, a ratio at most `lo`
gives `c` the sign opposite to `D₂`, and a ratio at least `hi` gives it the
same sign. -/
theorem ratio_sign {c D₂ D₃ lo hi : ℝ} (D₀ : D₂ ≠ 0)
    (P : 0 < c → (0 < D₂ → lo*D₂ < D₃) ∧ (D₂ < 0 → hi*D₂ < D₃))
    (N : c < 0 → (D₂ < 0 → D₃ < lo*D₂) ∧ (0 < D₂ → D₃ < hi*D₂))
    (Z : c = 0 → lo < D₃/D₂ ∧ D₃/D₂ < hi) :
    (D₃/D₂ ≤ lo → c*D₂ < 0) ∧ (hi ≤ D₃/D₂ → 0 < c*D₂) := by
  rcases lt_trichotomy c 0 with n | z | p
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases D₀.lt_or_gt with d | d
      · rw [div_le_iff_of_neg d] at h
        linarith [(N n).1 d]
      · exact mul_neg_of_neg_of_pos n d
    · rcases D₀.lt_or_gt with d | d
      · exact mul_pos_of_neg_of_neg n d
      · rw [le_div_iff₀ d] at h
        linarith [(N n).2 d]
  · obtain ⟨z₁, z₂⟩ := Z z
    exact ⟨fun h => absurd h (not_le.mpr z₁), fun h => absurd h (not_le.mpr z₂)⟩
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases D₀.lt_or_gt with d | d
      · exact mul_neg_of_pos_of_neg p d
      · rw [div_le_iff₀ d] at h
        linarith [(P p).1 d]
    · rcases D₀.lt_or_gt with d | d
      · rw [le_div_iff_of_neg d] at h
        linarith [(P p).2 d]
      · exact mul_pos p d

/-- The side of the second window gives the sign of the vacuum term. Under any
natural response with `|Λ|π² ≤ 1/30`, in a space of curvature `k` with
`|k|π² ≤ 1/3`, take the readings of `probe_detects`. If `D₂ ≠ 0`, a ratio
`D₃/D₂ ≤ 59/10` gives `ΛD₂ < 0`, and a ratio `D₃/D₂ ≥ 32/5` gives
`ΛD₂ > 0`. -/
theorem probe_vacuum_sign {T : Natural} {Λ κ k : ℝ} {C : History} {f g : ℝ → Spin}
    {s t w : ℝ} (e : T.Represents Λ κ) (r : probe.Curved k T C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π) (n₀ : 4*π/3 ≤ C.τ t) (n₁ : C.τ t ≤ 8*π/3)
    (uw : w ∈ C.D) (c₀ : 0 ≤ C.η w) (c₁ : C.η w ≤ π)
    (L : probe.light.transition (g s) = 499/625) (M : probe.matter.transition (f s) = 577/625)
    (N : probe.light.transition (g t) = 247/625) (O : probe.light.transition (g w) = 121/625)
    (small : |Λ| * π^2 ≤ 1/30) (bent : |k| * π^2 ≤ 1/3) (D₀ : C.τ t/π - 20/9 ≠ 0) :
    ((C.τ w/π - 5)/(C.τ t/π - 20/9) ≤ 59/10 → Λ*(C.τ t/π - 20/9) < 0) ∧
      (32/5 ≤ (C.τ w/π - 5)/(C.τ t/π - 20/9) → 0 < Λ*(C.τ t/π - 20/9)) := by
  have π₂ : 0 < π^2 := by positivity
  rcases eq_or_ne k 0 with k₀ | k₀
  · -- In flat space the flat interval and window give the brackets.
    subst k₀
    have rf := r.flat
    obtain ⟨Wa, Wb, -⟩ := probe_window e rf us l₀ l₁ m₁ u b₀ b₁ n₁ uw c₀ c₁ L M N O
      (by linarith)
    obtain ⟨Ia, Ib⟩ := probe_interval e rf us l₀ l₁ m₁ u b₀ b₁ n₁ L M N (by linarith)
    refine ratio_sign D₀ (fun Λp => ?_) (fun Λn => ?_) (fun Λ₀ => ?_)
    · obtain ⟨i₁, i₂⟩ := Ia Λp
      obtain ⟨w₁, -⟩ := Wa Λp
      have a := mul_pos Λp π₂
      exact ⟨fun _ => by linarith, fun _ => by linarith⟩
    · obtain ⟨i₁, i₂⟩ := Ib Λn
      obtain ⟨-, w₂⟩ := Wb Λn
      have a := mul_neg_of_neg_of_pos Λn π₂
      exact ⟨fun _ => by linarith, fun _ => by linarith⟩
    · subst Λ₀
      exact absurd (probe_calibrated_gap e rf us l₀ l₁ m₁ u b₀ b₁ n₀ n₁ L M N) D₀
  · obtain ⟨R₁, R₂, R₃, R₄⟩ := probe_region e r us l₀ l₁ m₁ u b₀ b₁ n₁ uw c₀ c₁ L M N O
      small bent
    refine ratio_sign D₀ (fun Λp => ?_) (fun Λn => ?_) (fun Λ₀ => ?_)
    · have a := mul_pos Λp π₂
      rcases k₀.lt_or_gt with kn | kp
      · obtain ⟨h₁, h₂, h₃, -⟩ := R₃ Λp.le kn
        have q := mul_neg_of_neg_of_pos kn π₂
        exact ⟨fun _ => by linarith, fun _ => by linarith⟩
      · obtain ⟨-, h₂, h₃, -⟩ := R₁ Λp.le kp
        have q := mul_pos kp π₂
        exact ⟨fun _ => by linarith, fun _ => by linarith⟩
    · have a := mul_neg_of_neg_of_pos Λn π₂
      rcases k₀.lt_or_gt with kn | kp
      · obtain ⟨h₁, -, -, h₄⟩ := R₄ Λn.le kn
        have q := mul_neg_of_neg_of_pos kn π₂
        exact ⟨fun _ => by linarith, fun _ => by linarith⟩
      · obtain ⟨h₁, h₂, -, h₄⟩ := R₂ Λn.le kp
        have q := mul_pos kp π₂
        exact ⟨fun _ => by linarith, fun _ => by linarith⟩
    · subst Λ₀
      obtain ⟨-, w₁, w₂⟩ :=
        probe_curvature_window e r us l₀ l₁ m₁ u b₀ b₁ n₁ uw c₀ c₁ L M N O bent k₀
      exact ⟨by linarith, w₂⟩

/-- Outside the two windows the readings give the signs of both constants.
Under the hypotheses of `probe_vacuum_sign`, a ratio `D₃/D₂ ≤ 59/10` gives both
`Λ` and `k` the sign opposite to `D₂`. A ratio from `32/5` to `21/2` gives `Λ`
the sign of `D₂` and `k` the opposite sign. A ratio of at least `29/2` gives
both the sign of `D₂`. -/
theorem probe_signs {T : Natural} {Λ κ k : ℝ} {C : History} {f g : ℝ → Spin}
    {s t w : ℝ} (e : T.Represents Λ κ) (r : probe.Curved k T C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π) (n₀ : 4*π/3 ≤ C.τ t) (n₁ : C.τ t ≤ 8*π/3)
    (uw : w ∈ C.D) (c₀ : 0 ≤ C.η w) (c₁ : C.η w ≤ π)
    (L : probe.light.transition (g s) = 499/625) (M : probe.matter.transition (f s) = 577/625)
    (N : probe.light.transition (g t) = 247/625) (O : probe.light.transition (g w) = 121/625)
    (small : |Λ| * π^2 ≤ 1/30) (bent : |k| * π^2 ≤ 1/3) (D₀ : C.τ t/π - 20/9 ≠ 0) :
    ((C.τ w/π - 5)/(C.τ t/π - 20/9) ≤ 59/10 →
        Λ*(C.τ t/π - 20/9) < 0 ∧ k*(C.τ t/π - 20/9) < 0) ∧
      (32/5 ≤ (C.τ w/π - 5)/(C.τ t/π - 20/9) → (C.τ w/π - 5)/(C.τ t/π - 20/9) ≤ 21/2 →
        0 < Λ*(C.τ t/π - 20/9) ∧ k*(C.τ t/π - 20/9) < 0) ∧
      (29/2 ≤ (C.τ w/π - 5)/(C.τ t/π - 20/9) →
        0 < Λ*(C.τ t/π - 20/9) ∧ 0 < k*(C.τ t/π - 20/9)) := by
  obtain ⟨V₁, V₂⟩ :=
    probe_vacuum_sign e r us l₀ l₁ m₁ u b₀ b₁ n₀ n₁ uw c₀ c₁ L M N O small bent D₀
  obtain ⟨S₁, S₂⟩ := probe_sign e r us l₀ l₁ m₁ u b₀ b₁ n₀ n₁ uw c₀ c₁ L M N O small bent D₀
  exact ⟨fun h => ⟨V₁ h, S₁ (by linarith)⟩, fun h h' => ⟨V₂ h, S₁ h'⟩,
    fun h => ⟨V₂ (by linarith), S₂ h⟩⟩

end
end Theory.EventGeometry.Feedback
