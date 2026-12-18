import math.LaboratoryPairs
import math.UnsharpLaboratory
import math.MatrixObservations
import math.OperationalProperties

open Theory.OperationalProperties

namespace Theory.UnsharpLaboratory
noncomputable section
open Set Matrix QuantumOperations QuantumCone StateAutomorphisms MatrixLabs
open StateCount TestCones Postselection Apart Laboratory Reconstruction
open ModelOperations
open scoped ComplexOrder

variable {n : ℕ}
local notation "V" => Space n
local notation "S" => Operations.states (family n)
local notation "w" => TestsFor.total (MatrixLabs.tests n)

theorem positive {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Odds (MatrixLabs.tomography a b ha hb) (menu a).tests (menu b).tests :=
  fun z hz e he f hf => MatrixLabs.joint ha hb z hz e he.1 f hf.1

def laboratory : Labs MatrixLabs.tomography where
  tests := menu
  odds := fun _ _ ha hb => positive ha hb
  left := by
    intro a b ha hb
    apply (retain_iff _ _ _ (positive ha hb)).mpr
    exact fun z hz e he => conditions _ _ _ (labs.left a b ha hb) (labs.odds a b ha hb) z hz e he.1
  right := by
    intro a b ha hb
    have h : Odds (JointProducts.swap (MatrixLabs.tomography a b ha hb)) (menu b).tests (menu a).tests :=
      fun z hz f hf e he => (JointProducts.read_swap _ e f) ▸ positive ha hb z hz e he f hf
    apply (retain_iff _ _ _ h).mpr
    exact fun z hz e he => conditions _ _ _ (labs.right a b ha hb)
      (LaboratoryPairs.reverse_odds labs ha hb) z hz e he.1
  separate := by
    intro a b ha hb
    have h : ProductPreparations (MatrixLabs.tomography a b ha hb) := (quantumTables a b).prepare
    exact ⟨_,_,⟨labs_of_compatible _ _ _ _ (compatible_of_products _ _ _ _ h)
      (present ha) (present hb)⟩⟩

def devices : Dynamics laboratory where
  changes n := (family n).changes
  onto := MatrixLabs.dynamics.onto

abbrev O := observed devices

theorem states (n : ℕ) : (O n).states = (family n).states := MatrixLabs.normalized n

/-- The same setting approximates the desired probability on every input. -/
theorem approximation (n : ℕ) : Approximation (O n) := by
  intro e he ε hε
  rw [states] at he
  let t := min (ε/2) (1/4)
  have ht : 0 < t := by unfold t; positivity
  have small : t ≤ 1/2 := (min_le_right _ _).trans (by norm_num)
  have lt : t < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  refine ⟨blur t e,allowed_blur he ht small,?_⟩
  intro x hx
  rw [states] at hx
  rw [blur_apply hx]
  obtain ⟨lo,hi⟩ := he hx
  exact abs_lt.mpr ⟨by nlinarith,by nlinarith⟩
end
end Theory.UnsharpLaboratory
