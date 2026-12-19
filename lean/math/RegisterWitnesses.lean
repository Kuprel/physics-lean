import math.RegisterControls
import math.RegisterAccess

/-!
# Which product controls survive a pointwise stabilizer?

The registers have fixed preparations and tests. The stabilizer changes
only the actual controls. The three labels specify the two flips and
the requested pair operation used as witnesses.
-/
namespace Theory.RegisterControls
noncomputable section
open Matrix QuantumCone QuantumOperations QuantumSystems QuantumExample
open QuantumPairExample PairGates StateAutomorphisms ModelOperations ManyTables
open LocalExperiments
open scoped TensorProduct ComplexOrder Kronecker

variable {ι : Type} (S : Set ι) {x y : ι → Space 2}

theorem large_size {n : ℕ} (hn : 2 ≤ n) : 4 < size n :=
  lt_of_lt_of_le (by decide : 4 < 2 ^ 3)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ n+1))

theorem second_iff (hx : ∀ i, (x i).val ∈ densities (Fin 2)) :
    LocalTableActions.RightIdle model.tables (lab S x y) ↔ ∀ g ∈ bit.changes, ∀ i ∈ S, g (y i) = y i := by
  constructor
  · intro h g hg i hi
    obtain ⟨f,hf,e⟩ := h g hg
    exact joint_right_inj (hx i) ((on_joint e (x i) (y i)).symm.trans (hf.2 i hi))
  · intro fix g hg
    obtain ⟨f,hf,e⟩ := DeviceExample.right_idle g hg.1
    refine ⟨f,⟨hf,fun i hi => ?_⟩,e⟩
    exact (on_joint e (x i) (y i)).trans (congrArg (joint (x i)) (fix g hg i hi))

/-- All the wider registers can run the full pair group. At width
two the requested subgroup must fix every designated product. -/
theorem access_iff (hx : ∀ i, (x i).val ∈ densities (Fin 2)) (hy : ∀ i, (y i).val ∈ densities (Fin 2))
    {D : PairFromModel.Changes} (hd : D ≤ pairChanges) :
    IdlePlacement.PairAccess model.tables (lab S x y) sites D standard ↔
      ∀ R ∈ D, ∀ i ∈ S, R (label (x i) (y i)) = label (x i) (y i) := by
  have full (n : ℕ) : LocalUse model.tables sites n D standard (family (size n)) :=
    fun j hj R hr => DeviceExample.pair_use n j hj R (hd hr)
  have e := pair_iff S hx hy hd (full 1)
  constructor
  · exact fun h => e.mp (h 1 le_rfl)
  · intro fix n hn
    by_cases h : n = 1
    · subst n; exact e.mpr fix
    rw [large S x y (large_size (by omega : 2 ≤ n))]
    exact full n

inductive RegisterLaw
  | first | second | pair

namespace RegisterLaw

def left : RegisterLaw → Space 2
  | first => ground
  | _ => plus

def right : RegisterLaw → Space 2
  | second => ground
  | _ => plus

theorem left_mem (i : RegisterLaw) : (left i).val ∈ densities (Fin 2) := by
  cases i <;> first | exact ground_mem | exact plus_mem

theorem right_mem (i : RegisterLaw) : (right i).val ∈ densities (Fin 2) := by
  cases i <;> first | exact ground_mem | exact plus_mem

end RegisterLaw

end
end Theory.RegisterControls

namespace Theory.RegisterWidths
noncomputable section
open QuantumCone QuantumOperations QuantumSystems QuantumExample
open QuantumPairExample RegisterControls RegisterExtension ManyTables LocalExperiments

def limitedAt (n : ℕ) : QuantumTheory.Family quantumSystem :=
  Function.update family (size (n+1)) (limited n)

theorem here (n : ℕ) : limitedAt n (size (n+1)) = limited n :=
  Function.update_self ..

theorem elsewhere (n : ℕ) {k : ℕ} (h : k ≠ size (n+1)) :
    limitedAt n k = family k := Function.update_of_ne h ..

theorem sub (n k : ℕ) :
    (limitedAt n k).states = (family k).states ∧
    (limitedAt n k).effects = (family k).effects ∧
    (limitedAt n k).changes ≤ (family k).changes := by
  by_cases e : k = size (n+1)
  · subst k
    rw [here]
    exact ⟨rfl,rfl,fun _ h => h.1⟩
  rw [elsewhere n e]
  exact ⟨rfl,rfl,le_rfl⟩

theorem second (n : ℕ) (hn : 1 ≤ n) : LocalTableActions.RightIdle model.tables (limitedAt n) := by
  intro g hg
  have ne : 4 ≠ size (n+1) := fun a => by
    have he := size_inj (show size 1 = size (n+1) from a)
    omega
  rw [elsewhere n ne]
  exact DeviceExample.right_idle g ((sub n _).2.2 hg)

theorem missing (n m : ℕ) (hm : 1 ≤ m) :
    LocalUse model.tables sites m pairChanges standard (limitedAt n (size m)) ↔ m ≠ n+1 := by
  rw [full_pair_iff hm (sub n _).1]
  constructor
  · intro incl e
    subst m
    rw [here] at incl
    exact limited_proper n incl
  · intro e
    rw [elsewhere n (fun h => e (size_inj h))]

end
end Theory.RegisterWidths
