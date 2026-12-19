import math.RegisterWitnesses
import physics.BitTestLimits

/-!
# Independence of the two ports and pair access

Use the same quantum tables, sites, pair chart, requested subgroup and
one-bit controls. Only the available four-level controls vary.
-/
namespace Theory.RegisterControls
noncomputable section
open Axioms Matrix QuantumCone QuantumOperations QuantumSystems QuantumExample
open QuantumPairExample PairGates StateAutomorphisms ModelOperations ManyTables
open LocalExperiments
open scoped TensorProduct ComplexOrder Kronecker

variable {ι : Type} (S : Set ι) {x y : ι → Space 2}

/-- The appended-bit rule at every width reduces to the stabilizer
of each selected left factor. -/
theorem first_iff (hy : ∀ i, (y i).val ∈ densities (Fin 2)) :
    AppendIdle model.tables (lab S x y) ↔ ∀ g ∈ bit.changes, ∀ i ∈ S, g (x i) = x i := by
  constructor
  · intro h g hg i hi
    obtain ⟨f,hf,e⟩ := h 0 g hg
    exact joint_left_inj (hy i) ((on_joint e (x i) (y i)).symm.trans (hf.2 i hi))
  · intro fix n g hg
    obtain ⟨f,hf,e⟩ := DeviceExample.idle n g ((unchanged S x y _).2.2 hg)
    refine ⟨f,?_,e⟩
    cases n with
    | zero =>
      refine ⟨hf,fun i hi => ?_⟩
      exact (on_joint e (x i) (y i)).trans (congrArg (fun z => joint z (y i)) (fix g hg i hi))
    | succ n =>
      rw [large S x y (large_size (show 2 ≤ n+1+1 by omega))]
      exact hf

end
end Theory.RegisterControls

namespace Theory.RegisterControls
open Axioms
noncomputable section
open RegisterControls QuantumCone QuantumOperations QuantumSystems QuantumExample
open QuantumPairExample StateAutomorphisms ManyTables

namespace RegisterLaw

def holds (O : QuantumTheory.Family quantumSystem) : RegisterLaw → Prop
  | first => AppendIdle model.tables O
  | second => LocalTableActions.RightIdle model.tables O
  | pair => IdlePlacement.PairAccess model.tables O sites requests standard

/-- Each protected input obstructs just the corresponding operation.
The three inputs in order are 0+, +0 and ++. -/
theorem pattern (S : Set RegisterLaw) (law : RegisterLaw) :
    holds (lab S left right) law ↔ law ∉ S := by
  cases law with
  | first =>
    rw [holds,first_iff S right_mem]
    constructor
    · exact fun h hi => flip_moves (h _ flip_mem first hi)
    · intro h g hg i hi
      cases i with
      | first => exact absurd hi h
      | second | pair => exact bit_fixed hg
  | second =>
    rw [holds,second_iff S left_mem]
    constructor
    · exact fun h hi => flip_moves (h _ flip_mem second hi)
    · intro h g hg i hi
      cases i with
      | second => exact absurd hi h
      | first | pair => exact bit_fixed hg
  | pair =>
    have sub : requests ≤ pairChanges := fun _ hr => hr.1
    rw [holds,access_iff S left_mem right_mem sub]
    constructor
    · obtain ⟨R,hr,moves⟩ := request_moves
      exact fun h hi => moves (h R hr pair hi)
    · intro h R hr i hi
      cases i with
      | pair => exact absurd hi h
      | first => exact hr.2.1
      | second => exact hr.2.2

end RegisterLaw

end
end Theory.RegisterControls

namespace Theory.Axioms
noncomputable section
open RegisterControls QuantumCone QuantumOperations QuantumSystems QuantumExample
open QuantumPairExample StateAutomorphisms ManyTables

/-- All eight truth assignments of the three register conditions
are realized. Only the four-level controls vary. The one-bit flip and the requested controlled Z are
the same throughout. -/
theorem independent_register_laws (omitted : Set RegisterLaw) :
    ∃ O : QuantumTheory.Family quantumSystem,
      (∀ n, (O n).states = (family n).states ∧ (O n).effects = (family n).effects ∧
        (O n).changes ≤ (family n).changes) ∧
      O 2 = bit ∧ (∀ n, 4 < n → O n = family n) ∧
      ∀ law, RegisterLaw.holds O law ↔ law ∉ omitted :=
  ⟨lab omitted RegisterLaw.left RegisterLaw.right,unchanged _ _ _,rfl,
    fun _ hn => large _ _ _ hn,RegisterLaw.pattern omitted⟩

/-- The test laws are compatible with every register pattern.
A3 uses the actual numbered register at every width. -/
theorem register_laws_with_tests (omitted : Set RegisterLaw) :
    ∃ O : QuantumTheory.Family quantumSystem,
      (∀ n, A1 (O n) ∧ A2 (O n)) ∧
      (∀ n, A3 (O (size n)) (matrix model.tables sites n)) ∧
      BitCompleteness (O 2) ∧
      ∀ law, RegisterLaw.holds O law ↔ law ∉ omitted := by
  obtain ⟨O,same,bitEq,_,pattern⟩ := independent_register_laws omitted
  refine ⟨O,fun n => ⟨?_,?_⟩,?_,?_,pattern⟩
  · unfold A1
    rw [(same n).1]
    intro x hx y hy a b ha hb hab
    exact convex_densities (ι := Fin n) (x := x.val) (y := y.val) hx hy ha hb hab
  · intro g hg e he
    rw [(same n).2.1] at he ⊢
    exact fun x hx => he (ModelOperations.moves (family n) ((same n).2.2 hg) hx)
  · intro n
    rw [numbered]
    unfold A3
    rw [(same _).1,(same _).2.1]
    intro p hp
    exact processing _ 1 (family _).changes.one_mem p (by
      intro i
      rcases hp i with h|h <;> simp [h])
  · rw [bitEq]
    exact BitTestLimits.of_all_effects _ (fun _ h => h)

end
end Theory.Axioms
