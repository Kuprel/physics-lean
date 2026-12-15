import FromAxioms.Stone
import FromAxioms.CyclicIsometry

/-!
# An invariant family of differentiable vectors is a core

We integrate the graph pairs over an orbit, use density in the original
Hilbert norm, and then differentiate the integrated pairs at zero. This
yields density in the graph norm even for unbounded generators.
-/

namespace FromAxioms.StoneCore
open Stone Filter Topology Complex Submodule
noncomputable section

private theorem stays {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ X) (hc : IsClosed (S : Set X)) {f d : ℝ → X}
    (h : ∀ t, HasDerivAt f (d t) t) (hd : ∀ t, d t ∈ S) (h₀ : f 0 = 0) (t : ℝ) :
    f t ∈ S := by
  let : IsClosed (S : Set X) := hc
  have hz (s : ℝ) : HasDerivAt (S.mkQL ∘ f) 0 s := by
    have H := S.mkQL.hasFDerivAt.comp_hasDerivAt s (h s)
    have he : S.mkQL (d s) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr (hd s)
    rw [he] at H
    exact H
  have H := is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt)
    (fun s => (hz s).deriv) t 0
  simp only [Function.comp_apply, h₀, map_zero] at H
  exact (Submodule.Quotient.mk_eq_zero S).mp H

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (F : Flow E)

/-- Time integrals depend boundedly on the initial state. -/
def integrated (t : ℝ) : E →L[ℂ] E := by
  let L : E →ₗ[ℂ] E := {
    toFun x := primitive F x t
    map_add' x y := by
      unfold primitive
      simp_rw [map_add]
      exact intervalIntegral.integral_add ((F.strong x).intervalIntegrable _ _)
        ((F.strong y).intervalIntegrable _ _)
    map_smul' c x := by
      unfold primitive
      simp_rw [map_smul]
      exact intervalIntegral.integral_smul _ _ }
  exact L.mkContinuous |t| fun x => by
    rw [mul_comm, ← sub_zero t]
    exact intervalIntegral.norm_integral_le_of_norm_le_const (f := fun s => F.U s x)
      fun s _ => (F.U s).norm_map x |>.le

def pair (t : ℝ) : E →L[ℂ] E × E :=
  (integrated F t).prod (I • ((F.U t).toContinuousLinearEquiv.toContinuousLinearMap -
    ContinuousLinearMap.id ℂ E))

omit [CompleteSpace E] in
theorem pair_apply (t : ℝ) (x : E) :
    pair F t x = (primitive F x t, I • (F.U t x - x)) := rfl

theorem pair_deriv (x : (generator F).domain) (t : ℝ) :
    HasDerivAt (fun s => pair F s x.val) (F.U t x.val, F.U t (generator F x)) t := by
  simp_rw [pair_apply]
  have h := ((schrodinger F x t).sub_const x.val).const_smul I
  rw [smul_smul, mul_neg, I_mul_I, neg_neg, one_smul] at h
  exact (fundamental F x.val t).prodMk h

theorem graph_closed_span {J : Type*} (a b : J → E) (ht : CyclicIsometry.Total a)
    (hv : ∀ i, HasDerivAt (fun t => F.U t (a i)) (-I • b i) 0)
    (hi : ∀ i t, ∃ j, a j = F.U t (a i)) :
    (span ℂ (Set.range fun i => (a i, b i))).topologicalClosure = (generator F).graph := by
  let S := span ℂ (Set.range fun i => (a i, b i))
  let G := S.topologicalClosure
  have hc : IsClosed (G : Set (E × E)) := S.isClosed_topologicalClosure
  let v (i : J) : (generator F).domain := ⟨a i, (hv i).differentiableAt⟩
  have he (i : J) : generator F (v i) = b i :=
    smul_right_injective E (neg_ne_zero.mpr I_ne_zero) ((at_zero F (v i)).unique (hv i))
  apply le_antisymm
  · apply S.topologicalClosure_minimal _ (self_adjoint F).isClosed
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (generator F).mem_graph_iff.mpr ⟨v i,rfl,he i⟩
  have hd (i : J) (t : ℝ) : (F.U t (a i), F.U t (generator F (v i))) ∈ G := by
    obtain ⟨j,hj⟩ := hi i t
    have hj' : (⟨F.U t (v i).val, invariant F (v i) t⟩ : (generator F).domain) = v j :=
      Subtype.ext hj.symm
    rw [← commute, hj', he, ← hj]
    exact S.le_topologicalClosure (subset_span ⟨j,rfl⟩)
  have hall (t : ℝ) (z : E) : pair F t z ∈ G := by
    let T := G.comap (pair F t).toLinearMap
    have ht' : T = ⊤ := by
      apply CyclicIsometry.full ht (hc.preimage (pair F t).continuous)
      intro i
      exact stays (G.restrictScalars ℝ) hc (pair_deriv F (v i)) (hd i)
        (by simp [pair_apply, primitive, F.zero]) t
    exact show z ∈ T from ht'.symm ▸ mem_top
  intro p hp
  obtain ⟨x,hx,hy⟩ := (generator F).mem_graph_iff.mp hp
  change (p.1,p.2) ∈ G
  rw [← hx, ← hy]
  have h := hasDerivAt_iff_tendsto_slope_zero.mp (pair_deriv F x 0)
  rw [F.zero, F.zero] at h
  apply hc.mem_of_tendsto h
  filter_upwards with t
  exact (G.restrictScalars ℝ).smul_mem _ (G.sub_mem (hall _ _) (hall _ _))

end
end FromAxioms.StoneCore
