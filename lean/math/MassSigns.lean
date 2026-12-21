import math.MassMargin

/-!
# An isolated mass from two signs and no fitted coefficients

A single strict inequality detects visibility once the open gap
above the candidate has been established. For a genuine isolated
mass both signs hold together at every sufficiently late index.
-/
namespace Theory.MassLaplace
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open Real

def signs (b : ℝ) (u : ℕ → ℝ) (n : ℕ) :=
  0 < margin b u n ∧ 0 ≤ change b u n

variable {μ : Measure ℝ} {m η : ℝ} (h : regular μ) (s : μ (Iio m) = 0)
include h s

theorem change_nonneg (g : μ (Ioo m (m+η)) = 0) (n : ℕ) :
    0 ≤ change (exp (-η)) (value μ m) n := by
  have v : ∀ᵐ x ∂μ, x ∉ Ioo m (m+η) := ae_iff.mpr (by simpa [Set.Ioo] using g)
  rw [← (change_integral h m (exp (-η)) n).2]
  apply integral_nonneg_of_ae
  filter_upwards [supported.mp s,v] with x p q
  rw [change_point]
  rcases p.eq_or_lt with rfl|a
  · simp
  have u : m+η ≤ x := le_of_not_gt fun b => q ⟨a,b⟩
  apply mul_nonneg_of_nonpos_of_nonpos
  · exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
      (sub_nonpos.mpr (exp_le_one_iff.mpr (sub_nonpos.mpr a.le)))
  exact sub_nonpos.mpr (exp_le_exp.mpr (by linarith only [u]))

theorem gap_iff_change :
    μ (Ioo m (m+η)) = 0 ↔ ∃ᶠ n in atTop, 0 ≤ change (exp (-η)) (value μ m) n :=
  ⟨fun g => (Eventually.of_forall (change_nonneg h s g)).frequently,
    fun k => margin_gap h s (increasing h s (exp_pos _) k)⟩

theorem positive_weight (d : 0 < η)
    (k : Monotone (margin (exp (-η)) (value μ m)))
    (j : ∃ n, 0 < margin (exp (-η)) (value μ m) n) : 0 < μ.real {m} := by
  obtain ⟨n,u⟩ := j
  have e := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr d))
  exact pos_of_mul_pos_right (u.trans_le (margin_le h s k n)) e.le

theorem isolation_by_signs (d : 0 < η) :
    isolated μ m η ↔ ∃ᶠ n in atTop, signs (exp (-η)) (value μ m) n := by
  constructor
  · rintro ⟨a,c,_,g⟩
    have u := mul_pos (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr d)))
      (ENNReal.toReal_pos a.ne' c)
    apply Eventually.frequently
    filter_upwards [(margin_limit h s (exp (-η))).eventually (lt_mem_nhds u)] with n b
    exact ⟨b,change_nonneg h s g n⟩
  intro f
  have k := increasing h s (exp_pos _) (f.mono fun _ v => v.2)
  have w := positive_weight h s d k (f.mono fun _ v => v.1).exists
  obtain ⟨a,c⟩ := ENNReal.toReal_pos_iff.mp w
  exact ⟨a,c.ne,s,margin_gap h s k⟩

end
end Theory.MassLaplace
