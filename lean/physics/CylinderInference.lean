import math.CylinderInference
import physics.CylinderStress
import physics.ThreeReturnClock

/-!
# Identifying the dimension from normalized cylinder packets

The two sets of observations can come from different realizations.
In particular one can compare the radial mode sum with the boundary
tensor construction. The three-return test uses time evolution.
The shell test measures only pairwise probabilities.
-/
namespace Theory.Cylinder.Inference
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.ScalarProbe Real Set

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] {n : ℕ}

variable [CompleteSpace H] [CompleteSpace K]

theorem returns (B : Model H) (x : Sphere) (a : Clock) : reading B x a = a.read := by
  funext j
  rw [reading,B.temporal,height,Nat.sub_add_cancel a.valid]
  rfl

theorem three (B : Model H) (C : Model K) (x y : Sphere) (a b : Clock)
    (h₁ : reading B x a 1 = reading C y b 1)
    (h₂ : reading B x a 2 = reading C y b 2)
    (h₃ : reading B x a 3 = reading C y b 3) :
    a = b ∧ reading B x a = reading C y b := by
  simp only [returns] at *
  have e := ThreeReturns.rigidity h₁ h₂ h₃
  exact ⟨e,congrArg Clock.read e⟩

theorem two (B : Model H) (C : Model K) (x y : Sphere) :
    ∃ a b : Clock, a.d ≠ b.d ∧ reading B x a 1 = reading C y b 1 ∧
      reading B x a 2 = reading C y b 2 ∧ reading B x a 3 ≠ reading C y b 3 := by
  simp only [returns]
  exact ThreeReturns.solution.2

end
end Theory.Cylinder.Inference
