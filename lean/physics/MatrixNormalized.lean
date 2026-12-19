import physics.NormalizedLaboratories
import physics.LaboratoryPairs
import math.IdentityObservations

set_option autoImplicit false

/-!
# Normalized experiments on complex matrices

Use the trace and the Kronecker table at every size. The two ports of
each trial use the same bounded effects as the single-system laboratory.
Only the reference bit needs a finite list of separating effects.
-/
namespace Theory.MatrixNormalized
noncomputable section
open Set QuantumCone QuantumOperations MatrixLabs Reconstruction LaboratoryPairs
open Axioms FiniteData

/-- Total weight and joint coordinates, including the unused zero level. -/
def data : FiniteData quantumSystem where
  total n := (MatrixLabs.weight n).total
  table a b := (quantumTables a b).table

abbrev ops := observed dynamics

theorem preparations : WeightedPreparations ops data := by
  intro n
  exact ⟨(MatrixLabs.weight n).pos, rfl, fun hn => MatrixLabs.present hn⟩

/-- The calibration equations hold by construction on the matrix laboratory. -/
def trial (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : Trial ops data a b where
  E := experiment dynamics (ReconstructionObstruction.units ha hb)
  first _ _ := rfl
  second _ _ := rfl
  joint _ _ _ := rfl

theorem normalized :
    ∃ (n : ℕ) (p : Fin n → (family 2).effects), Nonempty (Normalized family data p) := by
  rw [← MatrixLabs.same_family]
  have two : Nontrivial (ops 2).states := ReconstructionObstruction.bit_nontrivial
  obtain ⟨n,p,bit,closed⟩ := LaboratoryPairs.reference dynamics
    (ReconstructionObstruction.units (a := 2) (b := 2) (by decide) (by decide))
    (TestCones.closed_of_complete (MatrixLabs.complete _)) two
  obtain ⟨mix,generated,present⟩ := weightedPreparations_iff.mp preparations
  refine ⟨n,p,⟨{
    coordinates := generated
    present := present
    empty := ?_
    trial := trial
    mix := mix
    joint := fun _ _ ha hb => LaboratoryPairs.independent dynamics
      (ReconstructionObstruction.units ha hb)
    left := fun _ _ ha hb z e => (LaboratoryPairs.condition dynamics
      (ReconstructionObstruction.units ha hb) z e).1
    right := fun _ _ ha hb z e => (LaboratoryPairs.reverse_condition dynamics
      (ReconstructionObstruction.units ha hb) z e).1
    group := ?_
    bit := bit
    closed := closed
    tomography := fun _ _ ha hb => LaboratoryPairs.tomography dynamics
      (ReconstructionObstruction.units ha hb)
  }⟩⟩
  · exact ⟨fun x y => Subtype.ext (Matrix.ext fun i _ => Fin.elim0 i)⟩
  · intro a
    exact (BinaryRecords.regroup _ _ _ (preparations.spans a)).mpr
      ⟨ReconstructionObstruction.certain a, (MatrixLabs.labs.tests a).complement⟩

end
end Theory.MatrixNormalized
