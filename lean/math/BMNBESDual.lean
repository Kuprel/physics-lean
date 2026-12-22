import math.BMNBESFourth
import math.BMNBESLargeRoots
import math.BMNBetheRate
import math.BMNBetheMatch
import math.BMNThreeExample

/-!
# One dynamical phase passes the weak particle and strong string tests
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Filter Topology Set
open ThreeLoop (Branches Path FromDiagrams)

variable {J n : ℕ} {g : ℝ} {x f : ℝ → ℝ} {E : ℝ → ℝ → Prop}

def ParticleTest (E : ℝ → ℝ → Prop) (J n : ℕ) :=
  ∃ f : ℝ → ℝ, Path E J n f ∧
    Tendsto (fun g => (f g - (level J n g-2))/g^3) (𝓝[>] 0) (𝓝 0)

end
end Theory.PlaneWave.BES
