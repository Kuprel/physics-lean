import math.OperationalFaces

/-!
# Extending a change while preserving an intermediate face

Restrict a physical pair operation to the bit by restriction to the face. Extend back in
two steps, through the face excluding 00. This supplies the
precise extension used in SwapCnot when the nested embeddings are
calibrated to the indicated faces.
-/
namespace Theory.PairExtensions
noncomputable section
open Set ModelOperations OperationalFaces ThreeDimensions SwapCnot

variable {V U W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U]
    [AddCommGroup W] [Module ℝ W] {L : Operations V} {M : Operations U} {R : Operations W}
    {i : V →ₗ[ℝ] U} {j : U →ₗ[ℝ] W}

/-- A calibrated pair chart relates the physically available actions to
their displayed coordinate matrices in both directions. -/
structure Presentation (R : Operations W) (C : W → Pair 2)
    (G : Set (Module.End ℝ (Pair 2))) : Prop where
  faithful : InjOn C R.states
  decode : ∀ h ∈ G, ∃ f ∈ R.changes, ∀ x ∈ R.states, h (C x) = C (f x)
  encode : ∀ f ∈ R.changes, ∃ h ∈ G, ∀ x ∈ R.states, h (C x) = C (f x)
end
end Theory.PairExtensions
