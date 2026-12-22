import math.ChargeWindows
import math.ChargeSectors

/-!
# Unsigned entropy from a positive finite-window partition function

An exact alternative test for U31 takes rank large at a fixed penalty,
then increases the penalty. This formulation needs no canonical saddle,
differentiability of the limiting pressure, or absence of a phase transition.
The basis and the two parities are unchanged.
-/
namespace Theory.ChargeGrowth
noncomputable section
set_option autoImplicit false
open UnsolvedTargets AdSCharges Set Filter Real

variable {B : ℕ → Type*} {Q : ∀ N, B N → QuantumNumbers}
  {N : ℕ} {δ d t ε : ℝ}

theorem double (S : ℝ) (b : 0 < ε) :
    ∀ᶠ N in atTop, growth S N + growth S N < growth (S+ε) N := by
  filter_upwards [cheap b,eventually_ge_atTop 1] with N k n
  have m : 2 ≤ cost N := by
    unfold cost
    exact le_trans (by decide : 2 ≤ (10*1^2+1)^5)
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left n 2)) _) _)
  have r : (2:ℝ) < growth ε N := lt_of_le_of_lt (by exact_mod_cast m) k
  rw [growth_add,← mul_two]
  exact mul_lt_mul_of_pos_left r (growth_pos _ _)

end
end Theory.ChargeGrowth
