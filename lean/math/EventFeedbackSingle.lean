import math.EventFeedbackSign

/-!
# Which constant moves the returns

`probe_window` puts the ratio `D₃/D₂` of the sixth gap `D₃ = τ_w/π - 5` to the
fourth gap `D₂ = τ_t/π - 20/9` between `21/2` and `29/2` when space is flat
and the vacuum term is not zero. This file proves the mirror statement. With
no vacuum term and a curvature `k ≠ 0`, the brackets of `probe_region` put
the ratio between `6` and `32/5`. So a ratio outside that window shows a
vacuum term, and when only one of the two constants is present the ratio says
which one it is.

The bound `|k|π² ≤ 1/3`, and `|Λ|π² ≤ 1/20` for the flat window, are
assumptions of the proofs.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set

open Lovelock

/-- Brackets with the right signs put a ratio inside a window. -/
theorem inside_window {D₂ D₃ a b : ℝ} (h : D₂ ≠ 0)
    (A : D₂ < 0 → D₃ < a*D₂ ∧ b*D₂ < D₃) (B : 0 < D₂ → a*D₂ < D₃ ∧ D₃ < b*D₂) :
    a < D₃/D₂ ∧ D₃/D₂ < b := by
  rcases h.lt_or_gt with n | p
  · exact ⟨(lt_div_iff_of_neg n).mpr (A n).1, (div_lt_iff_of_neg n).mpr (A n).2⟩
  · exact ⟨(lt_div_iff₀ p).mpr (B p).1, (div_lt_iff₀ p).mpr (B p).2⟩

/-- With the calibrated response in flat space the fourth gap is zero. -/
theorem probe_calibrated_gap {T : Natural} {κ : ℝ} {C : History} {f g : ℝ → Spin} {s t : ℝ}
    (e : T.Represents 0 κ) (r : probe.Coupled T C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π) (n₀ : 4*π/3 ≤ C.τ t) (n₁ : C.τ t ≤ 8*π/3)
    (L : probe.light.transition (g s) = 499/625) (M : probe.matter.transition (f s) = 577/625)
    (N : probe.light.transition (g t) = 247/625) :
    C.τ t/π - 20/9 = 0 := by
  have π₀ := pi_pos
  have h₂ := ((probe_vacuum e r us l₀ l₁ m₁ u b₀ b₁ n₀ n₁ L M N).2.1).mp rfl
  have O₂ := probe_order r.toMotion u n₀ n₁
  have τt : C.τ t = 20*π/9 := by
    rcases lt_trichotomy (C.τ t) (20*π/9) with h | h | h
    · exact absurd h₂ (O₂.2 h).ne
    · exact h
    · exact absurd h₂ (O₂.1 h).ne'
  rw [sub_eq_zero, div_eq_iff π₀.ne', τt]
  ring

/-- The curvature window. Under any natural response with no vacuum term, in
a space of curvature `k ≠ 0` with `|k|π² ≤ 1/3`, take the readings of
`probe_window`. Then `D₂ ≠ 0` and `6 < D₃/D₂ < 32/5`. -/
theorem probe_curvature_window {T : Natural} {κ k : ℝ} {C : History} {f g : ℝ → Spin}
    {s t w : ℝ} (e : T.Represents 0 κ) (r : probe.Curved k T C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π) (n₁ : C.τ t ≤ 8*π/3)
    (uw : w ∈ C.D) (c₀ : 0 ≤ C.η w) (c₁ : C.η w ≤ π)
    (L : probe.light.transition (g s) = 499/625) (M : probe.matter.transition (f s) = 577/625)
    (N : probe.light.transition (g t) = 247/625) (O : probe.light.transition (g w) = 121/625)
    (bent : |k| * π^2 ≤ 1/3) (k₀ : k ≠ 0) :
    C.τ t/π - 20/9 ≠ 0 ∧ 6 < (C.τ w/π - 5)/(C.τ t/π - 20/9) ∧
      (C.τ w/π - 5)/(C.τ t/π - 20/9) < 32/5 := by
  have π₂ : 0 < π^2 := by positivity
  obtain ⟨R₁, R₂, R₃, R₄⟩ := probe_region e r us l₀ l₁ m₁ u b₀ b₁ n₁ uw c₀ c₁ L M N O
    (by rw [abs_zero, zero_mul]; norm_num) bent
  rcases k₀.lt_or_gt with kn | kp
  · obtain ⟨h₁, -, h₃, -⟩ := R₃ le_rfl kn
    obtain ⟨-, g₂, -, g₄⟩ := R₄ le_rfl kn
    have q := mul_neg_of_neg_of_pos kn π₂
    have D : 0 < C.τ t/π - 20/9 := by linarith
    exact ⟨D.ne', inside_window D.ne' (fun n => (lt_asymm D n).elim)
      (fun _ => ⟨by linarith, by linarith⟩)⟩
  · obtain ⟨h₁, h₂, -, h₄⟩ := R₁ le_rfl kp
    obtain ⟨-, -, g₃, -⟩ := R₂ le_rfl kp
    have q := mul_pos kp π₂
    have D : C.τ t/π - 20/9 < 0 := by linarith
    exact ⟨D.ne, inside_window D.ne (fun _ => ⟨by linarith, by linarith⟩)
      (fun p => (lt_asymm D p).elim)⟩

/-- A ratio outside the curvature window shows a vacuum term. Under any
natural response, in a space of curvature `k` with `|k|π² ≤ 1/3`, take the
readings of `probe_detects`. If `D₂ ≠ 0` and `D₃/D₂` is at most `6` or at
least `32/5`, then `Λ ≠ 0`. No bound on `Λ` is needed. -/
theorem probe_detects_vacuum {T : Natural} {Λ κ k : ℝ} {C : History} {f g : ℝ → Spin}
    {s t w : ℝ} (e : T.Represents Λ κ) (r : probe.Curved k T C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π) (n₀ : 4*π/3 ≤ C.τ t) (n₁ : C.τ t ≤ 8*π/3)
    (uw : w ∈ C.D) (c₀ : 0 ≤ C.η w) (c₁ : C.η w ≤ π)
    (L : probe.light.transition (g s) = 499/625) (M : probe.matter.transition (f s) = 577/625)
    (N : probe.light.transition (g t) = 247/625) (O : probe.light.transition (g w) = 121/625)
    (bent : |k| * π^2 ≤ 1/3) (D₀ : C.τ t/π - 20/9 ≠ 0)
    (out : (C.τ w/π - 5)/(C.τ t/π - 20/9) ≤ 6 ∨
      32/5 ≤ (C.τ w/π - 5)/(C.τ t/π - 20/9)) : Λ ≠ 0 := by
  rintro rfl
  rcases eq_or_ne k 0 with k₀ | k₀
  · subst k₀
    exact D₀ (probe_calibrated_gap e r.flat us l₀ l₁ m₁ u b₀ b₁ n₀ n₁ L M N)
  · obtain ⟨-, w₁, w₂⟩ :=
      probe_curvature_window e r us l₀ l₁ m₁ u b₀ b₁ n₁ uw c₀ c₁ L M N O bent k₀
    rcases out with o | o <;> linarith

/-- When only one constant is present, the ratio says which. Under any natural
response with `|Λ|π² ≤ 1/20`, in a space of curvature `k` with `|k|π² ≤ 1/3`,
take the readings of `probe_detects` and suppose `Λ = 0` or `k = 0`. If
`D₂ ≠ 0`, a ratio `D₃/D₂` below `21/2` shows that only the curvature is
present, and a ratio above `32/5` shows that only the vacuum term is. -/
theorem probe_which {T : Natural} {Λ κ k : ℝ} {C : History} {f g : ℝ → Spin} {s t w : ℝ}
    (e : T.Represents Λ κ) (r : probe.Curved k T C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π) (n₀ : 4*π/3 ≤ C.τ t) (n₁ : C.τ t ≤ 8*π/3)
    (uw : w ∈ C.D) (c₀ : 0 ≤ C.η w) (c₁ : C.η w ≤ π)
    (L : probe.light.transition (g s) = 499/625) (M : probe.matter.transition (f s) = 577/625)
    (N : probe.light.transition (g t) = 247/625) (O : probe.light.transition (g w) = 121/625)
    (small : |Λ| * π^2 ≤ 1/20) (bent : |k| * π^2 ≤ 1/3) (single : Λ = 0 ∨ k = 0)
    (D₀ : C.τ t/π - 20/9 ≠ 0) :
    ((C.τ w/π - 5)/(C.τ t/π - 20/9) < 21/2 → Λ = 0 ∧ k ≠ 0) ∧
      (32/5 < (C.τ w/π - 5)/(C.τ t/π - 20/9) → k = 0 ∧ Λ ≠ 0) := by
  rcases single with Λ₀ | k₀
  · subst Λ₀
    have k₀ : k ≠ 0 := by
      rintro rfl
      exact D₀ (probe_calibrated_gap e r.flat us l₀ l₁ m₁ u b₀ b₁ n₀ n₁ L M N)
    obtain ⟨-, -, w₂⟩ :=
      probe_curvature_window e r us l₀ l₁ m₁ u b₀ b₁ n₁ uw c₀ c₁ L M N O bent k₀
    exact ⟨fun _ => ⟨rfl, k₀⟩, fun h => (lt_asymm h w₂).elim⟩
  · subst k₀
    have rf := r.flat
    have Λ₀ : Λ ≠ 0 := by
      rintro rfl
      exact D₀ (probe_calibrated_gap e rf us l₀ l₁ m₁ u b₀ b₁ n₀ n₁ L M N)
    obtain ⟨-, -, W⟩ := probe_window e rf us l₀ l₁ m₁ u b₀ b₁ n₁ uw c₀ c₁ L M N O small
    obtain ⟨-, w₁, -⟩ := W Λ₀
    exact ⟨fun h => (lt_asymm h w₁).elim, fun _ => ⟨rfl, Λ₀⟩⟩

/-- A ratio between the windows shows both constants. Under the hypotheses of
`probe_which` without `Λ = 0 ∨ k = 0`, a ratio `D₃/D₂` strictly between `32/5`
and `21/2` shows `Λ ≠ 0` and `k ≠ 0`. -/
theorem probe_both {T : Natural} {Λ κ k : ℝ} {C : History} {f g : ℝ → Spin} {s t w : ℝ}
    (e : T.Represents Λ κ) (r : probe.Curved k T C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π) (n₀ : 4*π/3 ≤ C.τ t) (n₁ : C.τ t ≤ 8*π/3)
    (uw : w ∈ C.D) (c₀ : 0 ≤ C.η w) (c₁ : C.η w ≤ π)
    (L : probe.light.transition (g s) = 499/625) (M : probe.matter.transition (f s) = 577/625)
    (N : probe.light.transition (g t) = 247/625) (O : probe.light.transition (g w) = 121/625)
    (small : |Λ| * π^2 ≤ 1/20) (bent : |k| * π^2 ≤ 1/3) (D₀ : C.τ t/π - 20/9 ≠ 0)
    (above : 32/5 < (C.τ w/π - 5)/(C.τ t/π - 20/9))
    (below : (C.τ w/π - 5)/(C.τ t/π - 20/9) < 21/2) : Λ ≠ 0 ∧ k ≠ 0 := by
  have W := fun single => probe_which e r us l₀ l₁ m₁ u b₀ b₁ n₀ n₁ uw c₀ c₁ L M N O small bent
    single D₀
  refine ⟨fun Λ₀ => ?_, fun k₀ => ?_⟩
  · exact ((W (Or.inl Λ₀)).2 above).2 Λ₀
  · exact ((W (Or.inr k₀)).1 below).2 k₀

end
end Theory.EventGeometry.Feedback
