import math.BMNBESScaling

/-!
# All bounded scaled roots have the same mode and the least root is among them
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Filter Topology Set Real

structure Family (g : ℝ) (n : ℕ) (x : ℕ → ℝ) : Prop where
  solves : ∀ᶠ J in atTop, Solution J n g (x J)
  bounded : ∃ b : ℝ, ∀ᶠ J in atTop, J*x J ≤ b

end
end Theory.PlaneWave.BES
