import math.WeightedOmission
import physics.WeightedReachability
import physics.OperationalFaces

namespace Theory.WeightedOmission
noncomputable section
open Set StateCount Apart ModelOperations Axioms WeightedReachability

/-- A zero test on the identity inclusion satisfies all the omission
clauses. Those clauses alone cannot force a strict dimension increase. -/
theorem trivial_omission {A : StateCount.System} (O : Operations A.Space) :
    OmissionFace O O 0 LinearMap.id ∧ A19 O O LinearMap.id ∧
    A20 O O LinearMap.id ∧ A21 O O LinearMap.id ∧ ¬ Nonempty (ProperFace A A) := by
  refine ⟨⟨fun _ _ _ _ h => h,by ext; simp⟩,fun f hf => ⟨f,hf,fun _ _ => rfl⟩,
    fun f hf => ⟨f,hf,fun _ _ => rfl⟩,fun f hf _ => ⟨f,hf,fun _ _ => rfl⟩,?_⟩
  rintro ⟨F⟩
  exact lt_irrefl _ F.count_lt

end
end Theory.WeightedOmission
