import math.StaticExperiments

/-!
# Leading powers at infinity

A nonzero finite limit after rescaling determines both the exponent and
the coefficient. This statement applies to arbitrary real-valued functions.
-/

namespace Theory.PowerTails
open Filter Topology

theorem lower_exponent {f : ℝ → ℝ} {i j : ℕ} {c : ℝ} (hij : i < j)
    (h : Tendsto (fun r : ℝ => r^j * f r) atTop (𝓝 c)) :
    Tendsto (fun r : ℝ => r^i * f r) atTop (𝓝 0) := by
  have decay : Tendsto (fun r : ℝ => r⁻¹ ^ (j-i)) atTop (𝓝 0) := by
    simpa [zero_pow (Nat.sub_ne_zero_of_lt hij)] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow (j-i)
  have limit := h.mul decay
  rw [mul_zero] at limit
  refine limit.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  change r^j * f r * r⁻¹ ^ (j-i) = r^i * f r
  have eq : r^j = r^i * r^(j-i) := by rw [← pow_add, Nat.add_sub_of_le hij.le]
  rw [eq, inv_pow]
  field_simp

theorem unique {f : ℝ → ℝ} {i j : ℕ} {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (p : Tendsto (fun r : ℝ => r^i * f r) atTop (𝓝 a))
    (q : Tendsto (fun r : ℝ => r^j * f r) atTop (𝓝 b)) :
    i = j ∧ a = b := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact (ha (tendsto_nhds_unique p (lower_exponent h q))).elim
  · exact ⟨rfl,tendsto_nhds_unique p q⟩
  · exact (hb (tendsto_nhds_unique q (lower_exponent h p))).elim

theorem inverse_power (k : ℕ) :
    Tendsto (fun r : ℝ => r^k * r⁻¹ ^ k) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [← mul_pow, mul_inv_cancel₀ hr.ne', one_pow]

end Theory.PowerTails

namespace Theory.StaticExperiments
noncomputable section

/-- A neutral pair and a transparent screen. The exponent remains a parameter. -/
def inversePower (k : ℕ) : StaticTest Unit Unit where
  pair := ()
  sourceCharge := fun _ => 0
  probeCharge := fun _ => 0
  neutral := ⟨rfl,rfl⟩
  sourceRadius := fun _ => 1
  probeRadius := fun _ => 1
  bare := fun _ r => r⁻¹ ^ k
  screened := fun _ _ r => r⁻¹ ^ k
  admissible := fun _ _ _ => True

end
end Theory.StaticExperiments
