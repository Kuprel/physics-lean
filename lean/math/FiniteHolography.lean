import math.FiniteHolographyStatement
import math.DropletDyson

/-!
# Exact scalar reconstruction in the finite-rank oscillator

The interior readings fix the height-dependent probes. Their limits
give one and only one vacuum-preserving unitary matching the dynamics
and the complete operator graphs. This proves the closed oscillator
statement. The full physical theories in U23 are separate targets.
-/
namespace Theory.FiniteHolography
noncomputable section
set_option autoImplicit false
open MatrixOscillator HamiltonianDictionary

variable {n : ℕ} [NeZero n] {D : Data n}

theorem Reads.unique_unitary (h : Reads D) :
    ∃! U : MatrixSpace n ≃ₗᵢ[ℂ] ParticleSpace n, Matches D U := by
  refine ⟨unitary n,⟨vacuum_map n,time,generators n,h.graph,h.matching,h.driven⟩,?_⟩
  intro V e
  apply (unique_implementation n).unique _ (implements n)
  exact ⟨⟨e.vacuum,fun a x z =>
    (e.fields a x z).trans (h.domain a _ _)⟩,e.energy⟩

theorem Reads.duality (h : Reads D) :
    UnsolvedTargets.duality (empty n) (filled n) (action (matrixFlow n)) (action (particleFlow n))
      (FieldGraph.probe matrixState) (observable D) matrixZ (bulkZ D) := by
  rw [h.probe_eq]
  exact ⟨unitary n,vacuum_map n,time,(dictionary n).2,fun J => (h.source_eq J).symm⟩

theorem exact_at (n : ℕ) [NeZero n] : ExactAt n :=
  ⟨unique_data n,fun _ h =>
    ⟨h.unique_unitary,h.source_limit,(zero_current n).1,h.normalized,h.duality⟩⟩

/-- No theory, unitary, source equality or regularity assumption is a parameter. -/
theorem finite_holography : Exact := by
  intro n h
  let : NeZero n := ⟨by omega⟩
  exact exact_at n

end
end Theory.FiniteHolography
