import Mathlib
import math.Irreducible

/-!
# An essential self-adjointness criterion for dense graphs

A symmetric graph is essentially self-adjoint if its adjoint graph
is still symmetric. Identify the double adjoint via the orthogonal
complement in the Hilbert direct sum, without a domain assumption
on the second adjoint.
-/
namespace Theory.DiracHamiltonian
noncomputable section
open MeasureTheory Complex Set Filter Topology
open scoped InnerProductSpace SchwartzMap FourierTransform ContDiff
open WithLp Submodule
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem double_le (G : Submodule ℂ (H × H)) :
    G.adjoint.adjoint ≤ G.topologicalClosure := by
  let K := G.map (WithLp.linearEquiv 2 ℂ (H × H)).symm.toLinearMap
  have hmk : MapsTo (WithLp.ofLp (p := 2)) (K : Set (WithLp 2 (H × H))) (G : Set (H × H)) := by
    rintro _ ⟨p,hp,rfl⟩
    exact hp
  intro p hp
  have h : toLp 2 p ∈ Kᗮᗮ := by
    apply (mem_orthogonal _ _).mpr
    intro q hq
    have hm : (q.ofLp.2,-q.ofLp.1) ∈ G.adjoint := by
      rw [mem_adjoint_iff]
      intro a b hab
      have ht := (mem_orthogonal _ _).mp hq (toLp 2 (a,b)) ⟨(a,b),hab,rfl⟩
      simp only [prod_inner_apply,ofLp_fst,ofLp_snd] at ht
      simpa only [ofLp_fst,ofLp_snd,inner_neg_right,sub_neg_eq_add,add_comm] using ht
    have hs := (mem_adjoint_iff _ _).mp hp _ _ hm
    rw [prod_inner_apply]
    simp only [ofLp_fst,ofLp_snd]
    rw [inner_neg_left,← neg_add',neg_eq_zero] at hs
    exact hs
  rw [orthogonal_orthogonal_eq_closure] at h
  exact hmk.closure (prod_continuous_ofLp 2 H H) h

theorem essential {G : Submodule ℂ (H × H)}
    (hd : Dense {x | ∃ y, (x,y) ∈ G}) (hs : G ≤ G.adjoint)
    (ha : G.adjoint ≤ G.adjoint.adjoint) :
    G.toLinearPMap.graph = G ∧ G.toLinearPMap.IsClosable ∧
    G.toLinearPMap.closure.graph = G.adjoint ∧ IsSelfAdjoint G.toLinearPMap.closure := by
  let A := G.toLinearPMap
  have hg : A.graph = G := by
    apply Submodule.toLinearPMap_graph_eq
    intro p hp h₀
    apply hd.eq_zero_of_inner_right ℂ
    rintro x ⟨y,hxy⟩
    simpa [h₀] using (mem_adjoint_iff _ _).mp (hs hp) x y hxy
  have hD : Dense (A.domain : Set H) := by
    apply hd.mono
    rintro x ⟨y,hy⟩
    exact LinearPMap.mem_domain_of_mem_graph (hg.symm ▸ hy : (x,y) ∈ A.graph)
  have had := LinearPMap.adjoint_graph_eq_graph_adjoint hD
  rw [hg] at had
  have hc : IsClosed (G.adjoint : Set (H × H)) := by
    rw [← had]
    exact LinearPMap.adjoint_isClosed hD
  have he := le_antisymm (G.topologicalClosure_minimal hs hc) (ha.trans (double_le G))
  have hcl : A.IsClosable := ⟨A.adjoint,by rw [hg,he,had]⟩
  have hcg : A.closure.graph = G.adjoint := by
    rw [← hcl.graph_closure_eq_closure_graph,hg,he]
  refine ⟨hg,hcl,hcg,?_⟩
  have hd' : Dense (A.closure.domain : Set H) := hD.mono (LinearPMap.le_closure A).1
  apply LinearPMap.isSelfAdjoint_def.mpr
  apply LinearPMap.eq_of_eq_graph
  change (A.closure.adjoint).graph = A.closure.graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint hd',hcg]
  apply le_antisymm _ ha
  intro p hp
  exact (mem_adjoint_iff _ _).mpr fun x y h => (mem_adjoint_iff _ _).mp hp x y (hs h)


end
end Theory.DiracHamiltonian
