import math.UnsolvedTargets

/-!
# Disk coordinates at the order-three modular point

The coordinate w=(τ−ρ)/(τ−conj ρ) sends the physical upper half-plane
to the unit disk and ρ=(1+i√3)/2 to zero. In this coordinate the
modular transformation τ ↦ 1−1/τ is exactly multiplication by −ρ.
-/
namespace Theory.SelfDualCorner
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSCharges Set Filter Topology
open scoped ComplexConjugate

def modular (τ : ℂ) := 1-τ⁻¹

variable {τ z : ℂ}

theorem ne_one (p : ‖z‖ < 1) : 1-z ≠ 0 := sub_ne_zero.mpr fun e => by
  rw [← e,norm_one] at p
  exact lt_irrefl _ p

theorem not_zero (p : 0 < τ.im) : τ ≠ 0 := fun h => by simp [h] at p

def invariant (S : ℂ → Set ℝ) : Prop := ∀ τ, 0 < τ.im → S (modular τ) = S τ

end
end Theory.SelfDualCorner
