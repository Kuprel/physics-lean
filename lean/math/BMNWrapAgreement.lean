import math.BMNWrapSpectrum
import math.BMNWrapTelescope

/-!
# Two finite-size calculations of the Konishi coefficient
-/
namespace Theory.PlaneWave.Wrapping
noncomputable section
set_option autoImplicit false

open ThreeLoop Filter Topology
variable {r : ℝ}

def prediction (r g : ℝ) :=
  BES.level 2 1 g - 2 + r*(∑' m, contribution m)*(factor 2*g)^4

end
end Theory.PlaneWave.Wrapping
