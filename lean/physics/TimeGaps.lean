import math.TimeGaps
import physics.SliceMaps
import physics.SlicePath

/-!
# The ordered time tube in absolute coordinates

Relative to the origin, the first insertion has half a unit of
imaginary depth. Neighboring insertions have a full unit between them.
Reflecting one block therefore puts a full unit between the two blocks.
-/
namespace Theory.TimeGaps
open SectionDecay SliceMaps SlicePath SliceRun
open ScalarHamiltonian (K)
open ScalarTransfer (Model)
open SmearFourth (Weak)
open SliceChain (fill)
open HeatWords (domain)
open Complex
noncomputable section
variable {k : ℕ} {t : ℝ} {ht : Weak t}

theorem identify (A : Model ht) {p : ℂ} {z : Points k} (h : gaps p z ∈ domain (Fin k))
    (g : Profiles k) : ket A p (sequence z g) = operator A some h g := by
  rw [ket,diff_list,← decode,run_decode A h]
  rfl

end
end Theory.TimeGaps
