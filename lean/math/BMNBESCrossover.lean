import math.BMNBESKinematics
import math.BMNBESDual

/-!
# One relative asymptotic for all paths from weak to strong coupling
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Set Filter Topology
open Bethe (energy freq)

/-- The energy displacement as a fraction of the cubic large-charge discrepancy. -/
def fraction (J n : ℕ) (g : ℝ) :=
  -2 * J * (level J n g - Bethe.level J n g 0) / (g^3*(n:ℝ)^6)

variable {n : ℕ} {g x : ℕ → ℝ}

theorem couplings_pos (a : Tendsto g atTop (𝓝[>] 0)) :
    ∀ᶠ J in atTop, 0 < coupling J (g J) := by
  filter_upwards [eventually_gt_atTop 0,a.eventually self_mem_nhdsWithin] with J h q
  exact coupling_pos h q

end
end Theory.PlaneWave.BES
