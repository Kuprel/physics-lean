import FromAxioms.DoubleCommutant
import FromAxioms.TomitaGraph

/-!
# The adjoint graph of the generated von Neumann algebra

Two matrix elements suffice for the real orthogonal complement of the
graph of AΩ ↦ A*Ω. Passing to the double commutant leaves its closure
unchanged.
-/

namespace FromAxioms.VacuumAlgebra
noncomputable section
open DoubleCommutant ModularGraph TomitaGraph Submodule Set Complex
open scoped InnerProductSpace ComplexConjugate

variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {W : J → E →L[ℂ] E} (h : Family W) (Ω : E)

def pair (A : E →L[ℂ] E) : E × E := (A Ω,star A Ω)

include h in
theorem star_closed : star (range W) = range W := by
  have k : range W ⊆ star (range W) := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := h.star i
    exact Set.mem_star.mpr ⟨j,hj.symm⟩
  exact Subset.antisymm (Set.star_subset.mpr k) k

def algebra (h : Family W) : VonNeumannAlgebra E where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ (range W).centralizer
  centralizer_centralizer' := by
    change ((StarSubalgebra.centralizer ℂ (range W).centralizer : Set (E →L[ℂ] E)).centralizer).centralizer =
      (StarSubalgebra.centralizer ℂ (range W).centralizer : Set (E →L[ℂ] E))
    rw [StarSubalgebra.coe_centralizer,Set.star_centralizer,star_closed h,union_self]
    simp

theorem mem {A : E →L[ℂ] E} : A ∈ algebra h ↔ A ∈ (range W).centralizer.centralizer := by
  change A ∈ (StarSubalgebra.centralizer ℂ (range W).centralizer : Set (E →L[ℂ] E)) ↔ _
  rw [StarSubalgebra.coe_centralizer,Set.star_centralizer,star_closed h,union_self]

theorem gen (i : J) : W i ∈ algebra h := (mem h).mpr (Set.subset_centralizer_centralizer ⟨i,rfl⟩)

open scoped ClosedSubmodule in
theorem graph_mem {A : E →L[ℂ] E} (ha : A ∈ algebra h) :
    pair Ω A ∈ graph (pair Ω ∘ W) := by
  let G := graph (pair Ω ∘ W)
  let P := WithLp.prodContinuousLinearEquiv 2 ℝ E E
  let M := G.comap P.toLinearEquiv.toLinearMap
  have hc : IsClosed (M : Set (Pair E)) :=
    (words (pair Ω ∘ W)).isClosed_topologicalClosure.preimage P.continuous
  let : CompleteSpace M := hc.completeSpace_coe
  let : M.HasOrthogonalProjection := HasOrthogonalProjection.ofCompleteSpace M
  suffices WithLp.toLp 2 (pair Ω A) ∈ M from this
  rw [← M.orthogonal_orthogonal]
  apply (Mᗮ.mem_orthogonal _).mpr
  intro q hq
  let a := q.ofLp.1
  let b := q.ofLp.2
  have form (T : E →L[ℂ] E) (c : ℂ) :
      ⟪q,WithLp.toLp 2 (scale c (pair Ω T))⟫_ℝ =
        (c * (⟪a,T Ω⟫_ℂ + ⟪Ω,T b⟫_ℂ)).re := by
    rw [WithLp.prod_inner_apply,ClosedSubmodule.inner_real_eq_re_inner,
      ClosedSubmodule.inner_real_eq_re_inner]
    change (⟪a,c • T Ω⟫_ℂ).re + (⟪b,conj c • star T Ω⟫_ℂ).re = _
    rw [← inner_conj_symm b,conj_re,inner_smul_right,inner_smul_left,
      starRingEnd_self_apply,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left,mul_add,add_re]
  have e (i : J) (c : ℂ) : (c * (⟪a,W i Ω⟫_ℂ + ⟪Ω,W i b⟫_ℂ)).re = 0 := by
    rw [← form]
    exact (M.mem_orthogonal' _).mp hq _ (scale_mem _ c (generator_mem (pair Ω ∘ W) i))
  have k := transfer h ((mem h).mp ha) Ω b a Ω (fun i =>
    Complex.ext (by simpa using e i 1) (by simpa only [mul_re, I_re, I_im, zero_mul, one_mul, zero_sub,neg_eq_zero,zero_im] using e i I))
  have r := form A 1
  rw [k,mul_zero,zero_re,show scale 1 (pair Ω A) = pair Ω A by simp [scale]] at r
  exact r

def vectors (M : VonNeumannAlgebra E) (A : M) := pair Ω A.val

omit [CompleteSpace E] in
theorem graph_le {I : Type*} {x : J → E × E} {y : I → E × E}
    (e : ∀ i, x i ∈ graph y) : graph x ≤ graph y := by
  apply closure_minimal _ (words y).isClosed_topologicalClosure
  apply show words x ≤ graph y from ?_
  apply Submodule.span_le.mpr
  rintro _ ⟨c,i,rfl⟩
  exact scale_mem _ _ (e i)

theorem graph_eq : graph (vectors Ω (algebra h)) = graph (pair Ω ∘ W) := by
  apply le_antisymm
  · exact graph_le fun A => graph_mem h Ω A.property
  exact graph_le fun i => generator_mem (vectors Ω (algebra h)) ⟨_,gen h i⟩

/-- The modular operator defined using all bounded observables in M. -/
def modular (M : VonNeumannAlgebra E) := Delta (vectors Ω M)

theorem modular_eq : modular Ω (algebra h) = Delta (pair Ω ∘ W) := by
  funext x w
  unfold modular Delta
  rw [graph_eq h]

end
end FromAxioms.VacuumAlgebra
