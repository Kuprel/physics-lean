import math.EventFeedbackClosed
import math.EventFeedbackOpen

/-!
# The sign of the curvature

`EventFeedbackWindow` shows that a ratio `D₃/D₂` outside the open window from
`21/2` to `29/2` detects curvature, where `D₂ = τ_t/π - 20/9` and
`D₃ = τ_w/π - 5` compare the second and third returns of the probe with the
calibrated cubic. With the brackets of `EventFeedbackClosed` and
`EventFeedbackOpen`, the side of the window also gives the sign of the
curvature: below the window `k` and `D₂` have opposite signs, above it the same
sign.

The ranges `|Λ|π² ≤ 1/30` and `|k|π² ≤ 1/3` are assumptions of the proofs.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set

open Lovelock

/-- The ratio test when the curvature term is positive. -/
theorem ratio_closed {k D₂ D₃ : ℝ} (kp : 0 < k) (D₀ : D₂ ≠ 0)
    (A : 0 < D₂ → 21/2*D₂ < D₃) (B : D₂ < 0 → 29/2*D₂ < D₃) :
    (D₃/D₂ ≤ 21/2 → k*D₂ < 0) ∧ (29/2 ≤ D₃/D₂ → 0 < k*D₂) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases D₀.lt_or_gt with n | p
    · exact mul_neg_of_pos_of_neg kp n
    · rw [div_le_iff₀ p] at h
      linarith [A p]
  · rcases D₀.lt_or_gt with n | p
    · rw [le_div_iff_of_neg n] at h
      linarith [B n]
    · exact mul_pos kp p

/-- The ratio test when the curvature term is negative. -/
theorem ratio_open {k D₂ D₃ : ℝ} (kn : k < 0) (D₀ : D₂ ≠ 0)
    (A : D₂ < 0 → D₃ < 21/2*D₂) (B : 0 < D₂ → D₃ < 29/2*D₂) :
    (D₃/D₂ ≤ 21/2 → k*D₂ < 0) ∧ (29/2 ≤ D₃/D₂ → 0 < k*D₂) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases D₀.lt_or_gt with n | p
    · rw [div_le_iff_of_neg n] at h
      linarith [A n]
    · exact mul_neg_of_neg_of_pos kn p
  · rcases D₀.lt_or_gt with n | p
    · exact mul_pos_of_neg_of_neg kn n
    · rw [le_div_iff₀ p] at h
      linarith [B p]

/-- The fourth and sixth returns locate both constants. Under any natural
response with `|Λ|π² ≤ 1/30`, in a space of curvature `k` with `|k|π² ≤ 1/3`,
take the readings of `probe_window`. Then `D₂ = τ_t/π - 20/9` and
`D₃ = τ_w/π - 5` lie strictly between linear forms in `Λπ²` and `kπ²`, with
coefficients for each sign of `Λ` and `k`. -/
theorem probe_region {T : Natural} {Λ κ k : ℝ} {C : History} {f g : ℝ → Spin} {s t w : ℝ}
    (e : T.Represents Λ κ) (r : probe.Curved k T C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π) (n₁ : C.τ t ≤ 8*π/3)
    (uw : w ∈ C.D) (c₀ : 0 ≤ C.η w) (c₁ : C.η w ≤ π)
    (L : probe.light.transition (g s) = 499/625) (M : probe.matter.transition (f s) = 577/625)
    (N : probe.light.transition (g t) = 247/625) (O : probe.light.transition (g w) = 121/625)
    (small : |Λ| * π^2 ≤ 1/30) (bent : |k| * π^2 ≤ 1/3) :
    (0 ≤ Λ → 0 < k →
      47/125*(Λ*π^2) + (-6/125)*(k*π^2) < C.τ t/π - 20/9 ∧
      C.τ t/π - 20/9 < 399/1000*(Λ*π^2) + (-47/1000)*(k*π^2) ∧
      4423/1000*(Λ*π^2) + (-299/1000)*(k*π^2) < C.τ w/π - 5 ∧
      C.τ w/π - 5 < 1017/200*(Λ*π^2) + (-36/125)*(k*π^2)) ∧
    (Λ ≤ 0 → 0 < k →
      197/500*(Λ*π^2) + (-6/125)*(k*π^2) < C.τ t/π - 20/9 ∧
      C.τ t/π - 20/9 < 93/250*(Λ*π^2) + (-23/500)*(k*π^2) ∧
      598/125*(Λ*π^2) + (-37/125)*(k*π^2) < C.τ w/π - 5 ∧
      C.τ w/π - 5 < 209/50*(Λ*π^2) + (-57/200)*(k*π^2)) ∧
    (0 ≤ Λ → k < 0 →
      191/500*(Λ*π^2) + (-47/1000)*(k*π^2) < C.τ t/π - 20/9 ∧
      C.τ t/π - 20/9 < 81/200*(Λ*π^2) + (-49/1000)*(k*π^2) ∧
      4633/1000*(Λ*π^2) + (-291/1000)*(k*π^2) < C.τ w/π - 5 ∧
      C.τ w/π - 5 < 5349/1000*(Λ*π^2) + (-151/500)*(k*π^2)) ∧
    (Λ ≤ 0 → k < 0 →
      401/1000*(Λ*π^2) + (-47/1000)*(k*π^2) < C.τ t/π - 20/9 ∧
      C.τ t/π - 20/9 < 189/500*(Λ*π^2) + (-6/125)*(k*π^2) ∧
      626/125*(Λ*π^2) + (-36/125)*(k*π^2) < C.τ w/π - 5 ∧
      C.τ w/π - 5 < 4371/1000*(Λ*π^2) + (-299/1000)*(k*π^2)) := by
  have π₀ := pi_pos
  have π₂ : 0 < π^2 := by positivity
  obtain ⟨ηs, τs, ηt⟩ := probe_events r.toMotion us l₀ l₁ m₁ u b₀ b₁ L M N
  have ηw := probe_third r.toMotion uw c₀ c₁ O
  have s₀ : 0 < s := (C.light_increases.lt_iff_lt C.launch us).mp (by rw [C.light0]; exact l₀)
  have st : s < t := (C.light_increases.lt_iff_lt us u).mp (by rw [ηs, ηt]; linarith)
  have tw : t < w := (C.light_increases.lt_iff_lt u uw).mp (by rw [ηt, ηw]; linarith)
  have U := probe_bent_units e r uw
  have hs : s ∈ Icc 0 w := ⟨s₀.le, (st.trans tw).le⟩
  have ht : t ∈ Icc s w := ⟨st.le, tw.le⟩
  have Xs : C.η s/π = 1/3 := by rw [ηs, div_eq_iff π₀.ne']; ring
  have Ts : C.τ s/π = 2/3 := by rw [τs, div_eq_iff π₀.ne']; ring
  have Xt : C.η t/π = 2/3 := by rw [ηt, div_eq_iff π₀.ne']; ring
  have Tt : C.τ t/π ≤ 8/3 := by rw [div_le_iff₀ π₀]; linarith
  have Xw : C.η w/π = 1 := by rw [ηw, div_self π₀.ne']
  have Lb : |Λ*π^2| ≤ 1/30 := by rw [abs_mul, abs_of_pos π₂]; exact small
  have kb : |k*π^2| ≤ 1/3 := by rw [abs_mul, abs_of_pos π₂]; exact bent
  obtain ⟨Λ₁, Λ₂⟩ := abs_le.mp Lb
  obtain ⟨k₁, k₂⟩ := abs_le.mp kb
  refine ⟨fun Λp kp => ?_, fun Λn kp => ?_, fun Λp kn => ?_, fun Λn kn => ?_⟩
  · exact U.posClosed hs Xs Ts ht Xt Tt Xw (mul_nonneg Λp π₂.le) Λ₂ (mul_pos kp π₂) k₂
  · exact U.negClosed hs Xs Ts ht Xt Tt Xw (by linarith)
      (mul_nonpos_of_nonpos_of_nonneg Λn π₂.le) (mul_pos kp π₂) k₂
  · exact U.posOpen hs Xs Ts ht Xt Tt Xw (mul_nonneg Λp π₂.le) Λ₂ (by linarith)
      (mul_neg_of_neg_of_pos kn π₂)
  · exact U.negOpen hs Xs Ts ht Xt Tt Xw (by linarith)
      (mul_nonpos_of_nonpos_of_nonneg Λn π₂.le) (by linarith) (mul_neg_of_neg_of_pos kn π₂)

/-- The side of the window gives the sign of the curvature. Under any natural
response with `|Λ|π² ≤ 1/30`, in a space of curvature `k` with `|k|π² ≤ 1/3`,
take the readings of `probe_detects`. If `D₂ = τ_t/π - 20/9` is nonzero, a
ratio `D₃/D₂` of at most `21/2` gives `k D₂ < 0`, and a ratio of at least
`29/2` gives `k D₂ > 0`. -/
theorem probe_sign {T : Natural} {Λ κ k : ℝ} {C : History} {f g : ℝ → Spin} {s t w : ℝ}
    (e : T.Represents Λ κ) (r : probe.Curved k T C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π) (n₀ : 4*π/3 ≤ C.τ t) (n₁ : C.τ t ≤ 8*π/3)
    (uw : w ∈ C.D) (c₀ : 0 ≤ C.η w) (c₁ : C.η w ≤ π)
    (L : probe.light.transition (g s) = 499/625) (M : probe.matter.transition (f s) = 577/625)
    (N : probe.light.transition (g t) = 247/625) (O : probe.light.transition (g w) = 121/625)
    (small : |Λ| * π^2 ≤ 1/30) (bent : |k| * π^2 ≤ 1/3) (D₀ : C.τ t/π - 20/9 ≠ 0) :
    ((C.τ w/π - 5)/(C.τ t/π - 20/9) ≤ 21/2 → k*(C.τ t/π - 20/9) < 0) ∧
      (29/2 ≤ (C.τ w/π - 5)/(C.τ t/π - 20/9) → 0 < k*(C.τ t/π - 20/9)) := by
  rcases eq_or_ne k 0 with k₀ | k₀
  · -- In a flat space the ratio lies inside the window.
    subst k₀
    have d := fun out => probe_detects e r us l₀ l₁ m₁ u b₀ b₁ n₀ n₁ uw c₀ c₁ L M N O
      (by linarith) D₀ out
    exact ⟨fun h => absurd rfl (d (Or.inl h)), fun h => absurd rfl (d (Or.inr h))⟩
  have π₂ : 0 < π^2 := by positivity
  obtain ⟨R₁, R₂, R₃, R₄⟩ := probe_region e r us l₀ l₁ m₁ u b₀ b₁ n₁ uw c₀ c₁ L M N O small bent
  rcases k₀.lt_or_gt with kn | kp <;> rcases le_or_gt 0 Λ with Λp | Λn
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := R₃ Λp kn
    exact ratio_open kn D₀
      (fun _ => by linarith [mul_nonneg Λp π₂.le, mul_neg_of_neg_of_pos kn π₂])
      (fun _ => by linarith [mul_nonneg Λp π₂.le, mul_neg_of_neg_of_pos kn π₂])
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := R₄ Λn.le kn
    exact ratio_open kn D₀
      (fun _ => by linarith [mul_neg_of_neg_of_pos Λn π₂, mul_neg_of_neg_of_pos kn π₂])
      (fun _ => by linarith [mul_neg_of_neg_of_pos Λn π₂, mul_neg_of_neg_of_pos kn π₂])
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := R₁ Λp kp
    exact ratio_closed kp D₀
      (fun _ => by linarith [mul_nonneg Λp π₂.le, mul_pos kp π₂])
      (fun _ => by linarith [mul_nonneg Λp π₂.le, mul_pos kp π₂])
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := R₂ Λn.le kp
    exact ratio_closed kp D₀
      (fun _ => by linarith [mul_neg_of_neg_of_pos Λn π₂, mul_pos kp π₂])
      (fun _ => by linarith [mul_neg_of_neg_of_pos Λn π₂, mul_pos kp π₂])

end
end Theory.EventGeometry.Feedback
