import math.TestExtension
import math.BitTestLimits

/-!
# What the source predicates allow when all controls are identities

Changing the available transformations leaves every preparation, effect
and joint experiment unchanged. Fix each pure state's own coordinate as
its sector. The former sectorwise rule, idle extension, pair access
and both directions of the omission law still hold. Transitivity on all pure states rules out
this family even if one chooses a different label for every state.
-/
namespace Theory.IdentityControls
noncomputable section
open Set Matrix ModelOperations QuantumTheory ManyTables
open StateAutomorphisms KadisonWigner QuantumOperations QuantumCone
open scoped ComplexOrder Kronecker

variable {F : ℕ → StateCount.System} (O : Family F)

/-- Keep exactly the same states and tests at every level. -/
def restrict : Family F := fun n => {
  states := (O n).states
  effects := (O n).effects
  valid := (O n).valid
  changes := ⊥
  onto := by
    intro g hg
    obtain rfl : g = 1 := Submonoid.mem_bot.mp hg
    exact image_id _ }

/-- Any successful reconstruction would implement a nonidentity bit flip.
Surjectivity on density matrices prevents choosing a chart to hide it. -/
theorem bit_motion (h : Reconstructed O 2) :
    ∃ g ∈ (O 2).changes, ∃ x ∈ (O 2).states, g x ≠ x := by
  obtain ⟨C,hc⟩ := h
  have unit : Qubit.σxᴴ * Qubit.σx = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply,Fin.sum_univ_two,Qubit.σx,Matrix.one_apply]
  have density : basisP (0 : Fin 2) ∈ densities (Fin 2) := ketbra_mem (by simp)
  obtain ⟨x,hx,eq⟩ := hc.states.surjOn density
  obtain ⟨g,hg,flip⟩ := hc.gate _ unit
  refine ⟨g,hg,x,hx,fun fixed => ?_⟩
  have h := flip x hx
  rw [fixed,eq] at h
  have bad := congrArg (fun A => A 0 0) h
  simp only [conjN_apply,basisP_eq,Matrix.mul_apply,Fin.sum_univ_two,
    Matrix.conjTranspose_apply] at bad
  norm_num [Matrix.single_apply,Qubit.σx] at bad

theorem failure : ¬ Reconstructed (restrict O) 2 := by
  intro h
  obtain ⟨g,hg,x,_,ne⟩ := bit_motion _ h
  obtain rfl : g = 1 := Submonoid.mem_bot.mp hg
  exact ne rfl

/-- In this concrete family every density matrix and every bounded
linear probability rule is available. -/
abbrev lab := restrict family
end
end Theory.IdentityControls
