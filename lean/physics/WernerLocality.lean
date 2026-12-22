import math.WernerLocality
import physics.GrothendieckThree

/-!
# From the Born table to the order-three Grothendieck constant

A uniform shared bit removes the marginals from a local sign model.
Conversely, the signed sum of the four events recovers the correlations.
This treats every finite number of settings in one copy.
-/
namespace Theory.WernerLocality
noncomputable section
open Matrix NoisyBell Locc Qubit GrothendieckThree
open scoped Kronecker
variable {m n : ℕ}

theorem spin_threshold {v : ℝ} (hv : 0 ≤ v) : SpinLocal (state v) ↔ v ≤ 1 / K := by
  simp only [SpinLocal,joint,mixture_iff]
  exact threshold hv

end
end Theory.WernerLocality
