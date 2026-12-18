import math.PowerTails

/-!
# Static response functions

Only the large-distance exponent matters for decay and existence of
a lower power bound. A lower transmission factor can be tested using
a ratio wherever the unmodified signal is nonzero.
-/
namespace Theory.PowerTails
open Filter Topology Set

theorem decay_of_limit {f : ℝ → ℝ} {k : ℕ} (hk : 0 < k) {b : ℝ}
    (h : Tendsto (fun r : ℝ => r^k * f r) atTop (𝓝 b)) :
    Tendsto f atTop (𝓝 0) := by
  simpa using lower_exponent hk h

theorem lower_bound_of_limit {f : ℝ → ℝ} {k : ℕ} {b : ℝ} (hb : b ≠ 0)
    (h : Tendsto (fun r : ℝ => r^k * f r) atTop (𝓝 b)) :
    ∃ R : ℝ, 0 < R ∧ ∀ r > R, |b| / 2 ≤ r ^ k * |f r| := by
  have pos := abs_pos.mpr hb
  have ev := h.abs.eventually (lt_mem_nhds (show |b| / 2 < |b| by linarith))
  obtain ⟨R,hR⟩ := eventually_atTop.1 ev
  refine ⟨max R 1,lt_of_lt_of_le one_pos (le_max_right _ _),?_⟩
  intro r hr
  have hr0 := lt_trans one_pos ((le_max_right R 1).trans_lt hr)
  have a : |b| / 2 < |r^k * f r| := hR r ((le_max_left _ _).trans hr.le)
  rw [abs_mul,abs_of_pos (pow_pos hr0 _)] at a
  exact a.le

theorem transmission {η a b : ℝ} :
    η * a^2 ≤ a*b ↔ (a ≠ 0 → η ≤ b / a) := by
  by_cases ha : a = 0
  · simp [ha]
  rw [imp_iff_right ha]
  have id : a*b = b/a * a^2 := by field_simp
  rw [id, mul_le_mul_iff_left₀ (sq_pos_of_ne_zero ha)]

end Theory.PowerTails

namespace Theory.StaticExperiments
noncomputable section

/-- The same test body and the same screens, for two specified signals. -/
def response (f g : ℝ → ℝ) : StaticTest Unit Unit :=
  { inversePower 1 with bare := fun _ => f, screened := fun _ _ => g }

end
end Theory.StaticExperiments
