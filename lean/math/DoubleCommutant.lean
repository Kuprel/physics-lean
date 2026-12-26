import Mathlib
import math.Irreducible

/-!
# Two matrix elements in the double commutant

The orbit of a pair determines a closed subspace of H ⊕ H. The four
blocks of its orthogonal projection commute with the generators. This
suffices to transfer any linear identity between two matrix elements to
the full von Neumann algebra.
-/

namespace Theory.DoubleCommutant
noncomputable section
open Submodule Set
open scoped InnerProductSpace

variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {W : J → E →L[ℂ] E} {A : E →L[ℂ] E}

abbrev Pair (E : Type*) := WithLp 2 (E × E)
def both (T : E →L[ℂ] E) (p : Pair E) : Pair E :=
  WithLp.toLp 2 (T p.ofLp.1,T p.ofLp.2)

def flat := WithLp.prodContinuousLinearEquiv 2 ℂ E E

theorem continuous_both (T : E →L[ℂ] E) : Continuous (both T) :=
  flat.symm.continuous.comp ((T.prodMap T).continuous.comp flat.continuous)

theorem blocks (ha : A ∈ (range W).centralizer.centralizer)
    (P : Pair E →L[ℂ] Pair E) (h : ∀ i p, P (both (W i) p) = both (W i) (P p))
    (p : Pair E) : P (both A p) = both A (P p) := by
  let F := flat.toContinuousLinearMap.comp (P.comp flat.symm.toContinuousLinearMap)
  have hF (i : J) (x y : E) :
      F (W i x,W i y) = (W i (F (x,y)).1,W i (F (x,y)).2) :=
    congrArg WithLp.ofLp (h i (WithLp.toLp 2 (x,y)))
  have entry (T : E →L[ℂ] E) (k : ∀ i x, T (W i x) = W i (T x)) (x : E) :
      T (A x) = A (T x) := by
    have e : T ∈ (range W).centralizer := by
      rintro _ ⟨i,rfl⟩
      exact ContinuousLinearMap.ext fun x => (k i x).symm
    exact DFunLike.congr_fun (ha T e) x
  have left (x : E) : F (A x,0) = (A (F (x,0)).1,A (F (x,0)).2) := by
    have e (i : J) (y : E) := hF i y 0
    simp only [map_zero] at e
    exact Prod.ext
      (entry ((ContinuousLinearMap.fst ℂ E E).comp (F.comp (.inl ℂ E E)))
        (fun i y => congrArg Prod.fst (e i y)) x)
      (entry ((ContinuousLinearMap.snd ℂ E E).comp (F.comp (.inl ℂ E E)))
        (fun i y => congrArg Prod.snd (e i y)) x)
  have right (x : E) : F (0,A x) = (A (F (0,x)).1,A (F (0,x)).2) := by
    have e (i : J) (y : E) := hF i 0 y
    simp only [map_zero] at e
    exact Prod.ext
      (entry ((ContinuousLinearMap.fst ℂ E E).comp (F.comp (.inr ℂ E E)))
        (fun i y => congrArg Prod.fst (e i y)) x)
      (entry ((ContinuousLinearMap.snd ℂ E E).comp (F.comp (.inr ℂ E E)))
        (fun i y => congrArg Prod.snd (e i y)) x)
  apply flat.injective
  let x := p.ofLp.1
  let y := p.ofLp.2
  change F (A x,A y) = (A (F (x,y)).1,A (F (x,y)).2)
  have decomp (a b : E) : (a,b) = (a,0)+(0,b) := by simp
  rw [decomp (A x),decomp x,map_add,map_add,left,right]
  simp

variable [CompleteSpace E]

theorem commute (M : Submodule ℂ (Pair E)) [M.HasOrthogonalProjection]
    (inv : ∀ p ∈ M, both A p ∈ M) (adj : ∀ p ∈ M, both (star A) p ∈ M)
    (p : Pair E) : M.starProjection (both A p) = both A (M.starProjection p) := by
  apply eq_starProjection_of_mem_orthogonal (inv _ (M.starProjection_apply_mem p))
  rw [show both A p - both A (M.starProjection p) = both A (p - M.starProjection p) by
    simp [both]; rfl]
  apply (M.mem_orthogonal _).mpr
  intro q hq
  have e := (M.mem_orthogonal _).mp (sub_starProjection_mem_orthogonal p) _ (adj q hq)
  simp only [WithLp.prod_inner_apply,both,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left] at e ⊢
  exact e

/-- A unital, adjoint-closed family closed under products up to scalars. -/
structure Family (W : J → E →L[ℂ] E) : Prop where
  unit : ∃ i, W i = 1
  star : ∀ i, ∃ j, star (W i) = W j
  mul : ∀ i j, ∃ (c : ℂ) (k : J), W i * W j = c • W k

theorem transfer (h : Family W) (ha : A ∈ (range W).centralizer.centralizer)
    (x y a b : E) (e : ∀ i, ⟪a,W i x⟫_ℂ + ⟪b,W i y⟫_ℂ = 0) :
    ⟪a,A x⟫_ℂ + ⟪b,A y⟫_ℂ = 0 := by
  let p : Pair E := WithLp.toLp 2 (x,y)
  let q : Pair E := WithLp.toLp 2 (a,b)
  let L := span ℂ (range (fun i => both (W i) p))
  let M := L.topologicalClosure
  let : CompleteSpace M := L.isClosed_topologicalClosure.completeSpace_coe
  let : M.HasOrthogonalProjection := HasOrthogonalProjection.ofCompleteSpace M
  have init (i : J) : both (W i) p ∈ M := L.le_topologicalClosure (subset_span ⟨i,rfl⟩)
  have hp : p ∈ M := by
    obtain ⟨i,hi⟩ := h.unit
    have hi' := init i
    rw [hi] at hi'
    exact hi'
  have inv (i : J) : ∀ u ∈ M, both (W i) u ∈ M := by
    suffices (M : Set _) ⊆ (both (W i)) ⁻¹' (M : Set _) from fun _ hu => this hu
    apply closure_minimal _ (L.isClosed_topologicalClosure.preimage (continuous_both _))
    intro u hu
    change both (W i) u ∈ M
    change u ∈ L at hu
    induction hu using Submodule.span_induction with
    | mem u hmem =>
      obtain ⟨j,rfl⟩ := hmem
      obtain ⟨c,k,hk⟩ := h.mul i j
      change both (W i * W j) p ∈ M
      rw [hk]
      exact M.smul_mem c (init k)
    | zero => simp [both]; exact M.zero_mem
    | add u v _ _ iu iv =>
      rw [show both (W i) (u+v) = both (W i) u + both (W i) v by simp [both]; rfl]
      exact M.add_mem iu iv
    | smul c u _ iu =>
      rw [show both (W i) (c • u) = c • both (W i) u by simp [both]; rfl]
      exact M.smul_mem c iu
  have hc (i : J) := commute M (inv i) (by obtain ⟨j,hj⟩ := h.star i; rw [hj]; exact inv j)
  have hm : both A p ∈ M := by
    apply starProjection_eq_self_iff.mp
    rw [blocks ha _ hc p, starProjection_eq_self_iff.mpr hp]
  have ho : (M : Set _) ⊆ {u | ⟪q,u⟫_ℂ = 0} := by
    apply closure_minimal _ (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
    intro u hu
    change ⟪q,u⟫_ℂ = 0
    change u ∈ L at hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i,rfl⟩ := hu
      rw [WithLp.prod_inner_apply]
      exact e i
    | zero => simp
    | add _ _ _ _ ih jh => rw [inner_add_right,ih,jh,add_zero]
    | smul _ _ _ ih => rw [inner_smul_right,ih,mul_zero]
  have hq : ⟪q,both A p⟫_ℂ = 0 := ho hm
  rw [WithLp.prod_inner_apply] at hq
  exact hq

end
end Theory.DoubleCommutant
