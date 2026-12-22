import math.BMNWrapSpectrum
import physics.BMNFourMatch

/-!
# The wrapped four-letter spectrum from the original exchanges
-/
namespace Theory.PlaneWave.Wrapping
noncomputable section
set_option autoImplicit false

open ThreeLoop Matrix
variable {u : Line 2}

def gaugeCoeff := -2496+576*BES.zetaSum 3-1440*BES.zetaSum 5
def gaugeEnergy (t : ℝ) := energy4 t + gaugeCoeff*t^4

/-- Use the subtraction scheme of (3.8), the physical dressing value,
and the wrapping contribution with its full weight. -/
theorem physical_spectrum (η t b : ℝ) :
    Spectrum FourLoop.dressingValue (-4) η (BES.zetaSum 3) (BES.zetaSum 5) 1 t b ↔
      b = 0 ∨ b = gaugeEnergy t := by
  rw [spectrum]
  have e : energy FourLoop.dressingValue (-4) (BES.zetaSum 3) (BES.zetaSum 5) 1 t =
      gaugeEnergy t := by
    unfold energy FourLoop.dressingValue coefficient gaugeEnergy gaugeCoeff
    ring
  rw [e]

end
end Theory.PlaneWave.Wrapping
