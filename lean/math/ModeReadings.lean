import math.MassiveSpinorField
import math.PhotonVacuum
import math.TaggedReadings

/-!
# The four calculated contractions in the tagged exchange experiment

Each channel selects the actual mode integral. In particular the
spinor sign is fixed before the exchange convention is tested.
-/
namespace Theory.ModeReadings
noncomputable section
open SpinStatistics PremiseLinks FieldLocality PulseCausality

inductive Channel : ℂ → ℂ → Type
  | massless (κ b : ℂ) : Channel κ b
  | scalar (m : ℝ) (κ b : ℂ) : Channel κ b
  | spinor (m : ℝ) (hm : 0 < m) (i : Fin 2) (κ b : ℂ) : Channel κ b
  | photon : Channel 1 1

variable {κ l : ℂ}

def sign : Channel κ l → ℝ
  | .spinor _ _ _ _ _ => -1
  | _ => 1

end
end Theory.ModeReadings
