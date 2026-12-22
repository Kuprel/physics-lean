import math.ChargeTilts

/-!
# From a signed lower bound and ten unsigned tilts to U31

The lower bound allows arbitrary phases or cancellations. The estimates
away from the central potential must use positive terms. All bounds are
on the original basis, and can be given directly on finite partial sums.
-/
namespace Theory.ChargeGrowth
noncomputable section
set_option autoImplicit false
open UnsolvedTargets AdSCharges Set Filter Real

variable {B : ℕ → Type*} {Q : ∀ N, B N → QuantumNumbers}
  {a : Potential} {ρ : ∀ N, B N → ℂ} {δ h ε : ℝ}

theorem ten (e : 0 < ε) : ∀ᶠ N in atTop, 10 < growth ε N := by
  filter_upwards [cheap e,eventually_ge_atTop 1] with N h n
  have v : 10 ≤ cost N := le_trans (by decide : 10 ≤ (10*1^2+1)^5)
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left n 2)) _) _)
  exact lt_of_le_of_lt (by exact_mod_cast v) h

end
end Theory.ChargeGrowth
