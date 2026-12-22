import math.BMNFourLimit
import math.BMNBESDual

/-!
# A single positive mode fixes the four-loop dressing coefficient
-/
namespace Theory.PlaneWave.FourLoop
noncomputable section
set_option autoImplicit false

open ThreeLoop Filter Topology
variable {J n : ℕ} {β δ : ℝ} {f x : ℝ → ℝ}

def Passes (J n : ℕ) (β δ : ℝ) :=
  ∃ f : ℝ → ℝ, (∀ᶠ g in 𝓝[>] 0, Level J β δ g (f g)) ∧
    Tendsto (fun g => (f g-(BES.level J n g-2))/g^4) (𝓝[>] 0) (𝓝 0)

end
end Theory.PlaneWave.FourLoop
