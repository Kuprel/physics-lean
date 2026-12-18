import math.OperationalFaces
import math.OrderedLaboratories

/-!
# Realizing the joint table in laboratory coordinates

Only the four recorded outcome probabilities are compared with the
experiment. Grouping outcomes realizes the marginal, joint and total entries. These
linear functions together give the table map. Tomographic separation makes it faithful.
In the new coordinates tests are accepted only when an original effect
has exactly the same readings on physical preparations.
-/
namespace Theory.JointReadings
noncomputable section
open Set ModelOperations StateFromTests WeightedTables

variable {W : Type*} [AddCommGroup W] [Module ℝ W] (O : Operations W)
    {S B T U : Type*} (E : Experiment S B O.states T U)

/-- Represent an operation only if some original operation implements
it on every physical input. No extra physical controls are introduced. -/
def tables : Operations (Joint T U) where
  states := range (data E)
  effects := {q | ∃ e ∈ O.effects, ∀ z : O.states, q (data E z) = e z.val}
  changes := {
    carrier := {f | ∃ g ∈ O.changes, ∀ z : O.states, ∃ y : O.states,
      y.val = g z.val ∧ f (data E z) = data E y}
    one_mem' := ⟨1,O.changes.one_mem,fun z => ⟨z,rfl,rfl⟩⟩
    mul_mem' := by
      rintro f g ⟨u,hu,eu⟩ ⟨v,hv,ev⟩
      refine ⟨u*v,O.changes.mul_mem hu hv,fun z => ?_⟩
      obtain ⟨y,ey,fy⟩ := ev z
      obtain ⟨x,ex,fx⟩ := eu y
      exact ⟨x,ex.trans (congrArg u ey),(congrArg f fy).trans fx⟩ }
  onto := by
    rintro f ⟨u,hu,act⟩
    ext p
    constructor
    · rintro ⟨_,⟨z,rfl⟩,rfl⟩
      obtain ⟨y,_,eq⟩ := act z
      exact ⟨y,eq.symm⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨z,hz,eq⟩ := (O.onto u hu).symm.subset y.property
      obtain ⟨x,hx,move⟩ := act ⟨z,hz⟩
      exact ⟨_,mem_range_self _,move.trans (congrArg (data E) (Subtype.ext (hx.trans eq)))⟩
  valid := by
    rintro q ⟨e,he,eq⟩ _ ⟨z,rfl⟩
    rw [eq]
    exact O.valid _ he z.property
end
end Theory.JointReadings
