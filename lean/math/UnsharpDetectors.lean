import math.UnsharpReadout
import math.IdentityObservations
import math.UnsharpObservations

namespace Theory.UnsharpLaboratory
noncomputable section
open Set Matrix QuantumOperations StateCount LaboratoryPairs
open scoped ComplexOrder

variable {n a b : ℕ} {ι : Type*} [DecidableEq ι]

theorem units (ha : 1 ≤ a) (hb : 1 ≤ b) : LaboratoryPairs.Units laboratory ha hb :=
  ⟨certain a,certain b,(ReconstructionObstruction.units ha hb).total⟩

theorem detector_prob (e : ι ≃ Fin n) (t : ℝ) (x : Space n) (hx : x ∈ (O n).states)
    (i : ι) : (detector e t x i i).re = (1-t) * (chart e x i i).re + t / n := by
  rw [states] at hx
  simp [detector,unit hx,Matrix.smul_apply,Complex.real_smul]

end
end Theory.UnsharpLaboratory
