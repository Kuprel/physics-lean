import math.InterferenceReadout
import physics.Axioms

/-! # Comparing complex amplitudes at three reference settings -/
namespace Theory.ActionReadings
open Axioms InterferenceReadout
noncomputable section

/-- Both descriptions use the same binary measurement with the same
reference amplitude. Only the description changes. -/
def same (x y : ℂ) : Prop :=
  A22 (fun b : Bool => read (if b then x else y))

theorem equal {x y : ℂ} (h : same x y) : x = y :=
  read_iff.mp (h true false)

theorem same_iff {x y : ℂ} : same x y ↔ x = y := by
  refine ⟨equal, ?_⟩
  rintro rfl i j r b
  simp

theorem compared_eq : same = (Eq : ℂ → ℂ → Prop) :=
  funext fun _ => funext fun _ => propext same_iff

end
end Theory.ActionReadings
