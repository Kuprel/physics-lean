import math.EventFeedbackSign

/-!
# The response constants from the readings

`probe_region` bounds the gaps `D₂ = τ_t/π - 20/9` and `D₃ = τ_w/π - 5` by
linear forms in `Λπ²` and `kπ²`, one set for each sign of `Λ` and `k`.
Solving those bounds for the constants gives explicit intervals:
`probe_constants` puts `Λπ²` and `kπ²` between linear forms in `D₂` and `D₃`.
Each bound is a nonnegative combination of the brackets, so the proofs are
linear arithmetic.

The first two events also pin the coupling. The launch rate lies between
linear forms in `Λπ²` and `kπ²`, and the launch condition
`3R₀² = κπ² + Λπ² - 3kπ²` turns those bounds into `probe_coupling`.

The ranges `|Λ|π² ≤ 1/30` and `|k|π² ≤ 1/3` are assumptions of the proofs.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set

open Lovelock

/-- The fourth and sixth returns give intervals for both constants. Under any
natural response with `|Λ|π² ≤ 1/30`, in a space of curvature `k` with
`|k|π² ≤ 1/3`, take the readings of `probe_window`. Then, for each sign of `Λ`
and `k`, `Λπ²` and `kπ²` lie strictly between linear forms in
`D₂ = τ_t/π - 20/9` and `D₃ = τ_w/π - 5`. -/
theorem probe_constants {T : Natural} {Λ κ k : ℝ} {C : History} {f g : ℝ → Spin} {s t w : ℝ}
    (e : T.Represents Λ κ) (r : probe.Curved k T C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π) (n₁ : C.τ t ≤ 8*π/3)
    (uw : w ∈ C.D) (c₀ : 0 ≤ C.η w) (c₁ : C.η w ≤ π)
    (L : probe.light.transition (g s) = 499/625) (M : probe.matter.transition (f s) = 577/625)
    (N : probe.light.transition (g t) = 247/625) (O : probe.light.transition (g w) = 121/625)
    (small : |Λ| * π^2 ≤ 1/30) (bent : |k| * π^2 ≤ 1/3) :
    (0 ≤ Λ → 0 < k →
      (-211/100)*(C.τ t/π - 20/9) + 44/125*(C.τ w/π - 5) < Λ*π^2 ∧
      Λ*π^2 < (-339/100)*(C.τ t/π - 20/9) + 133/250*(C.τ w/π - 5) ∧
      (-373/10)*(C.τ t/π - 20/9) + 11/4*(C.τ w/π - 5) < k*π^2 ∧
      k*π^2 < (-501/10)*(C.τ t/π - 20/9) + 113/25*(C.τ w/π - 5)) ∧
    (Λ ≤ 0 → 0 < k →
      (-161/50)*(C.τ t/π - 20/9) + 543/1000*(C.τ w/π - 5) < Λ*π^2 ∧
      Λ*π^2 < (-269/100)*(C.τ t/π - 20/9) + 209/500*(C.τ w/π - 5) ∧
      (-473/10)*(C.τ t/π - 20/9) + 223/50*(C.τ w/π - 5) < k*π^2 ∧
      k*π^2 < (-87/2)*(C.τ t/π - 20/9) + 169/50*(C.τ w/π - 5)) ∧
    (0 ≤ Λ → k < 0 →
      (-111/50)*(C.τ t/π - 20/9) + 69/200*(C.τ w/π - 5) < Λ*π^2 ∧
      Λ*π^2 < (-133/50)*(C.τ t/π - 20/9) + 449/1000*(C.τ w/π - 5) ∧
      (-393/10)*(C.τ t/π - 20/9) + 14/5*(C.τ w/π - 5) < k*π^2 ∧
      k*π^2 < (-212/5)*(C.τ t/π - 20/9) + 371/100*(C.τ w/π - 5)) ∧
    (Λ ≤ 0 → k < 0 →
      (-7/2)*(C.τ t/π - 20/9) + 11/20*(C.τ w/π - 5) < Λ*π^2 ∧
      Λ*π^2 < (-109/50)*(C.τ t/π - 20/9) + 91/250*(C.τ w/π - 5) ∧
      (-256/5)*(C.τ t/π - 20/9) + 47/10*(C.τ w/π - 5) < k*π^2 ∧
      k*π^2 < (-379/10)*(C.τ t/π - 20/9) + 143/50*(C.τ w/π - 5)) := by
  have π₂ : 0 < π^2 := by positivity
  obtain ⟨R₁, R₂, R₃, R₄⟩ := probe_region e r us l₀ l₁ m₁ u b₀ b₁ n₁ uw c₀ c₁ L M N O small bent
  refine ⟨fun Λp kp => ?_, fun Λn kp => ?_, fun Λp kn => ?_, fun Λn kn => ?_⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := R₁ Λp kp
    exact ⟨by linarith [mul_nonneg Λp π₂.le, mul_pos kp π₂],
      by linarith [mul_nonneg Λp π₂.le, mul_pos kp π₂],
      by linarith [mul_nonneg Λp π₂.le, mul_pos kp π₂],
      by linarith [mul_nonneg Λp π₂.le, mul_pos kp π₂]⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := R₂ Λn kp
    exact ⟨by linarith [mul_nonpos_of_nonpos_of_nonneg Λn π₂.le, mul_pos kp π₂],
      by linarith [mul_nonpos_of_nonpos_of_nonneg Λn π₂.le, mul_pos kp π₂],
      by linarith [mul_nonpos_of_nonpos_of_nonneg Λn π₂.le, mul_pos kp π₂],
      by linarith [mul_nonpos_of_nonpos_of_nonneg Λn π₂.le, mul_pos kp π₂]⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := R₃ Λp kn
    exact ⟨by linarith [mul_nonneg Λp π₂.le, mul_neg_of_neg_of_pos kn π₂],
      by linarith [mul_nonneg Λp π₂.le, mul_neg_of_neg_of_pos kn π₂],
      by linarith [mul_nonneg Λp π₂.le, mul_neg_of_neg_of_pos kn π₂],
      by linarith [mul_nonneg Λp π₂.le, mul_neg_of_neg_of_pos kn π₂]⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := R₄ Λn kn
    exact ⟨by linarith [mul_nonpos_of_nonpos_of_nonneg Λn π₂.le, mul_neg_of_neg_of_pos kn π₂],
      by linarith [mul_nonpos_of_nonpos_of_nonneg Λn π₂.le, mul_neg_of_neg_of_pos kn π₂],
      by linarith [mul_nonpos_of_nonpos_of_nonneg Λn π₂.le, mul_neg_of_neg_of_pos kn π₂],
      by linarith [mul_nonpos_of_nonpos_of_nonneg Λn π₂.le, mul_neg_of_neg_of_pos kn π₂]⟩

/-- Bounds on the launch rate give bounds on the coupling through the launch
condition. -/
theorem coupling_between {R₀ K L k lo hi : ℝ} (la : 3*R₀^2 = K + L - 3*k) (h₀ : 0 ≤ lo)
    (h₁ : lo ≤ R₀) (h₂ : R₀ ≤ hi) : 3*lo^2 - L + 3*k ≤ K ∧ K ≤ 3*hi^2 - L + 3*k := by
  have q₁ : lo^2 ≤ R₀^2 := by nlinarith
  have q₂ : R₀^2 ≤ hi^2 := by nlinarith
  constructor <;> linarith

/-- The first two events pin the coupling. Under any natural response with
`|Λ|π² ≤ 1/30`, in a space of curvature `k` with `|k|π² ≤ 1/3`, take the
readings of `probe_window` at the first two events. Then, for each sign of `Λ`
and `k`, `κπ²` lies between `3r² - Λπ² + 3kπ²` at two launch rates `r` that are
linear in `Λπ²` and `kπ²`. -/
theorem probe_coupling {T : Natural} {Λ κ k : ℝ} {C : History} {f g : ℝ → Spin} {s t : ℝ}
    (e : T.Represents Λ κ) (r : probe.Curved k T C f g)
    (us : s ∈ C.D) (l₀ : 0 < C.η s) (l₁ : C.η s ≤ π) (m₁ : C.τ s ≤ 4*π/3)
    (u : t ∈ C.D) (b₀ : 0 ≤ C.η t) (b₁ : C.η t ≤ π) (n₁ : C.τ t ≤ 8*π/3)
    (L : probe.light.transition (g s) = 499/625) (M : probe.matter.transition (f s) = 577/625)
    (N : probe.light.transition (g t) = 247/625)
    (small : |Λ| * π^2 ≤ 1/30) (bent : |k| * π^2 ≤ 1/3) :
    (0 ≤ Λ → 0 ≤ k →
      3*(5 + (-1271/5000)*(Λ*π^2) + 159/2000*(k*π^2))^2 - Λ*π^2 + 3*(k*π^2) ≤ κ*π^2 ∧
      κ*π^2 ≤ 3*(5 + (-1499/10000)*(Λ*π^2) + 483/5000*(k*π^2))^2 - Λ*π^2 + 3*(k*π^2)) ∧
    (Λ ≤ 0 → 0 ≤ k →
      3*(5 + (-1499/10000)*(Λ*π^2) + 159/2000*(k*π^2))^2 - Λ*π^2 + 3*(k*π^2) ≤ κ*π^2 ∧
      κ*π^2 ≤ 3*(5 + (-1271/5000)*(Λ*π^2) + 483/5000*(k*π^2))^2 - Λ*π^2 + 3*(k*π^2)) ∧
    (0 ≤ Λ → k ≤ 0 →
      3*(5 + (-1271/5000)*(Λ*π^2) + 483/5000*(k*π^2))^2 - Λ*π^2 + 3*(k*π^2) ≤ κ*π^2 ∧
      κ*π^2 ≤ 3*(5 + (-1499/10000)*(Λ*π^2) + 159/2000*(k*π^2))^2 - Λ*π^2 + 3*(k*π^2)) ∧
    (Λ ≤ 0 → k ≤ 0 →
      3*(5 + (-1499/10000)*(Λ*π^2) + 483/5000*(k*π^2))^2 - Λ*π^2 + 3*(k*π^2) ≤ κ*π^2 ∧
      κ*π^2 ≤ 3*(5 + (-1271/5000)*(Λ*π^2) + 159/2000*(k*π^2))^2 - Λ*π^2 + 3*(k*π^2)) := by
  have π₀ := pi_pos
  have π₂ : 0 < π^2 := by positivity
  obtain ⟨ηs, τs, ηt⟩ := probe_events r.toMotion us l₀ l₁ m₁ u b₀ b₁ L M N
  have s₀ : 0 < s := (C.light_increases.lt_iff_lt C.launch us).mp (by rw [C.light0]; exact l₀)
  have st : s < t := (C.light_increases.lt_iff_lt us u).mp (by rw [ηs, ηt]; linarith)
  have U := probe_bent_units e r u
  have hs : s ∈ Icc 0 t := ⟨s₀.le, st.le⟩
  have ht : t ∈ Icc 0 t := ⟨(s₀.trans st).le, le_rfl⟩
  have Xs : C.η s/π = 1/3 := by rw [ηs, div_eq_iff π₀.ne']; ring
  have Ts : C.τ s/π = 2/3 := by rw [τs, div_eq_iff π₀.ne']; ring
  have Xt : C.η t/π = 2/3 := by rw [ηt, div_eq_iff π₀.ne']; ring
  have Tt : C.τ t/π ≤ 8/3 := by rw [div_le_iff₀ π₀]; linarith
  have Lb : |Λ*π^2| ≤ 1/30 := by rw [abs_mul, abs_of_pos π₂]; exact small
  have kb : |k*π^2| ≤ 1/3 := by rw [abs_mul, abs_of_pos π₂]; exact bent
  obtain ⟨Λ₁, Λ₂⟩ := abs_le.mp Lb
  obtain ⟨k₁, k₂⟩ := abs_le.mp kb
  refine ⟨fun Λp kp => ?_, fun Λn kp => ?_, fun Λp kn => ?_, fun Λn kn => ?_⟩
  · have q := U.posClosed_rates hs Xs Ts ht Xt Tt (mul_nonneg Λp π₂.le) Λ₂
      (mul_nonneg kp π₂.le) k₂
    exact coupling_between U.launch (by linarith [mul_nonneg kp π₂.le]) q.1 q.2
  · have q := U.negClosed_rates hs Xs Ts ht Xt Tt (by linarith)
      (mul_nonpos_of_nonpos_of_nonneg Λn π₂.le) (mul_nonneg kp π₂.le) k₂
    exact coupling_between U.launch
      (by linarith [mul_nonpos_of_nonpos_of_nonneg Λn π₂.le, mul_nonneg kp π₂.le]) q.1 q.2
  · have q := U.posOpen_rates hs Xs Ts ht Xt Tt (mul_nonneg Λp π₂.le) Λ₂ (by linarith)
      (mul_nonpos_of_nonpos_of_nonneg kn π₂.le)
    exact coupling_between U.launch (by linarith [mul_nonneg Λp π₂.le]) q.1 q.2
  · have q := U.negOpen_rates hs Xs Ts ht Xt Tt (by linarith)
      (mul_nonpos_of_nonpos_of_nonneg Λn π₂.le) (by linarith)
      (mul_nonpos_of_nonpos_of_nonneg kn π₂.le)
    exact coupling_between U.launch
      (by linarith [mul_nonpos_of_nonpos_of_nonneg Λn π₂.le]) q.1 q.2

end
end Theory.EventGeometry.Feedback
