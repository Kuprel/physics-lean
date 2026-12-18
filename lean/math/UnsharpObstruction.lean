import math.UnsharpReadout
import math.MatrixControlPaths
import math.SourceReconstruction

/-!
# A common pure sector does not guarantee perfect measurements

Use the actual density matrices, unitary controls, product experiments
and noisy tests of one family. All ordered local records are included.
The omission conditions require a complete distinguishing readout. There is
no such readout in this model at any size above one. This is exactly
where the exact discrimination condition excludes the example.
-/
namespace Theory.UnsharpLaboratory
noncomputable section
open Set Matrix QuantumOperations StateAutomorphisms KadisonWigner StateEffects
open ModelOperations MatrixControlPaths QuantumPairExample
open scoped ComplexOrder Matrix.Norms.L2Operator NNReal

/-- Whatever the chosen coordinates, reconstruction would make at least
one sharp binary test available by pulling back a rank-one projector. -/
theorem sharp {V : Type*} [AddCommGroup V] [Module ℝ V] {R : Operations V}
    {C : V →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ} (h : Identifies R C) :
    ∃ x ∈ R.states, ∃ y ∈ R.states, ∃ e ∈ R.effects, e x = 0 ∧ e y = 1 := by
  have prep (i : Fin 2) : basisP i ∈ densities (Fin 2) := ketbra_mem (by simp)
  obtain ⟨x,hx,ex⟩ := h.states.surjOn (prep 1)
  obtain ⟨y,hy,ey⟩ := h.states.surjOn (prep 0)
  have valid : Effect (basisP (0 : Fin 2)) := ⟨(prep 0).1,complement_pure (by simp)⟩
  obtain ⟨e,he,read⟩ := h.test _ valid
  refine ⟨x,hx,y,hy,e,he,?_,?_⟩
  · rw [read _ hx,ex]
    change (basisP (0 : Fin 2) * basisP 1).trace.re = 0
    rw [basisP_eq,basisP_eq,trace_single_mul,one_smul]
    norm_num [Matrix.single_apply]
  · rw [read _ hy,ey]
    change (basisP (0 : Fin 2) * basisP 0).trace.re = 1
    rw [basisP_eq,trace_single_mul,one_smul]
    norm_num [Matrix.single_apply]
end
end Theory.UnsharpLaboratory
