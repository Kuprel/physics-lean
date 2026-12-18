import physics.ExperimentalConditions
import math.PowerTails

/-!
# Static tests do not select a power

E1–E4 allow every positive integral inverse power, with the same
charges, radii, and admissible screens.
-/
namespace Theory.StaticExperiments
open ExperimentalConditions Filter Topology

theorem inversePower_facts {k : ℕ} (hk : 0 < k) :
    E1 (inversePower k) ∧ E2 (inversePower k) ∧
    E3 (inversePower k) ∧ E4 (inversePower k) := by
  refine ⟨?_,?_,⟨k,hk,1,one_pos,2,by norm_num,?_⟩,⟨1,one_pos,?_⟩⟩
  · intro r hr
    have h : 0 < r := lt_trans (by norm_num [clearance,inversePower]) hr
    exact pow_nonneg (inv_nonneg.mpr h.le) _
  · simpa [E2,inversePower,zero_pow hk.ne'] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow k
  · intro r hr
    have h : 0 < r := by linarith
    change 1 ≤ r^k * |r⁻¹ ^ k|
    rw [abs_of_nonneg (pow_nonneg (inv_nonneg.mpr h.le) _), ← mul_pow,
      mul_inv_cancel₀ h.ne', one_pow]
  · intro screen r _ _
    simp [inversePower,pow_two]

end Theory.StaticExperiments
