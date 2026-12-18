import math.SharpReadout
import physics.CompleteReadouts
import physics.BinaryDiscrimination

/-!
# Starting the register readout with two distinguishable preparations

BitCoordinates gives a nonconstant coordinate and A6 supplies its extreme values.
Rescale the coordinate. BitCompleteness gives one available test that distinguishes
the preparations giving the two extreme values.
-/
namespace Theory.SharpReadout
noncomputable section
open Set Laboratory StateCount Reconstruction CompleteReadouts StateFromTests

variable {F : ℕ → StateCount.System} {T : Tomography F} {L : Labs T} (D : Dynamics L)

theorem measured {S J P U : Type*} (E : Experiment S (observed D 2).states J P U)
    {n : ℕ} (tests : Fin n → U) (p : Fin n → Module.Dual ℝ (F 2).Space)
    (reads : ∀ x : (observed D 2).states, ∀ i, p i x.val = E.bit x (tests i))
    (a4 : Axioms.BitCoordinates E tests) (a5 : Axioms.A6 E tests)
    (a6 : Axioms.BitCompleteness (observed D 2)) :
    Nonempty (Complete (observed D 2) 2) := by
  let _ := a4.2
  exact finite (observed D 2) (L.tests 2).total (fun _ hx => hx.2)
    (L.tests 2).complement a6.approx a6.attain p (coords E tests)
    reads (BitGeometry.compact E tests a5) a4.1
end
end Theory.SharpReadout
