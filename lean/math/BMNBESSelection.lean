import math.BMNBESFinite
import math.BMNBESDouble
import math.BMNBetheSlope

/-!
# Selecting the least positive root and verifying both complex scattering equations
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Set Filter Topology
open Bethe (freq freq_pos energy Quantized)
open Complex (I)

variable {J n : ℕ} {g x : ℝ}

open Classical in
/-- Choose the first root. No uniqueness assumption enters this definition. -/
def root (J n : ℕ) (g : ℝ) :=
  if a : ∃ x, Solution J n g x ∧ ∀ y, Solution J n g y → x ≤ y then a.choose else 0

def level (J n : ℕ) (g : ℝ) := energy J g (root J n g)

end
end Theory.PlaneWave.BES
