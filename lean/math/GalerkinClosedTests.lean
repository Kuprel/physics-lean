import math.GalerkinWeakTests
import math.GalerkinCore

/-!
# Extending the weak equation by graph closure

This replaces an arbitrary test domain by the full domain of the
Hamiltonian whenever the test pairs form a graph core.
-/
namespace Theory.Galerkin
noncomputable section
set_option autoImplicit false
open Filter Topology Complex Submodule Stone
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {B : D → H} {ψ : ℝ → H}

theorem Equation.spanned (h : Equation (fun _ => B) ψ) {q : H × H}
    (u : q ∈ testGraph B) (t : ℝ) :
    HasDerivAt (fun s => ⟪ψ s,q.1⟫_ℂ) (I * ⟪ψ t,q.2⟫_ℂ) t := by
  induction u using Submodule.span_induction with
  | mem q u =>
    obtain ⟨y,rfl⟩ := u
    simp only [inner_smul_right,← mul_assoc,mul_neg,I_mul_I,neg_neg,one_mul]
    exact h y t
  | zero =>
    simp only [Prod.fst_zero,Prod.snd_zero,inner_zero_right,mul_zero]
    exact hasDerivAt_const _ _
  | add _ _ _ _ a b =>
    simpa only [Prod.fst_add,Prod.snd_add,inner_add_right,mul_add,Pi.add_def] using a.add b
  | smul c _ _ a =>
    simpa only [Prod.smul_fst,Prod.smul_snd,inner_smul_right,mul_left_comm I c] using
      a.const_mul c

theorem Equation.closed (h : Equation (fun _ => B) ψ) (b : Bounded ψ)
    (d : Dense (D : Set H)) {q : H × H} (a : q ∈ (testGraph B).topologicalClosure)
    (t : ℝ) : HasDerivAt (fun s => ⟪ψ s,q.1⟫_ℂ) (I * ⟪ψ t,q.2⟫_ℂ) t := by
  obtain ⟨z,g,v⟩ := mem_closure_iff_seq_limit.mp (show q ∈ closure (testGraph B : Set (H × H))
    from a)
  apply limit_derivative (l := atTop)
    (v := fun i s => ⟪ψ s,(z i).1⟫_ℂ)
    (d := fun i s => I * ⟪ψ s,(z i).2⟫_ℂ) (fun i => h.spanned (g i))
  · exact fun _ => tendsto_const_nhds.inner ((continuous_fst.tendsto q).comp v)
  exact (h.joint_pair b d tendsto_snd (((continuous_snd.tendsto q).comp v).comp tendsto_fst)).const_mul I

variable [CompleteSpace H] {F : Flow H}

theorem domain_dense (a : (testGraph B).topologicalClosure = (generator F).graph) :
    Dense (D : Set H) := by
  have u : testGraph B ≤ D.comap (LinearMap.fst ℂ H H) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    exact y.property
  intro x
  apply closure_minimal _ isClosed_closure (Stone.dense F x)
  intro z hz
  have e := (generator F).mem_graph ⟨z,hz⟩
  rw [← a] at e
  exact closure_minimal (s := (testGraph B : Set (H × H)))
    (t := Prod.fst ⁻¹' closure (D : Set H)) (fun _ w => subset_closure (u w))
    (isClosed_closure.preimage continuous_fst) e

end
end Theory.Galerkin
