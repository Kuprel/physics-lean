import FromAxioms.StoneCore

/-!
# Restricting the generator to an invariant Hilbert subspace

Projecting a total invariant family gives such a family for the
restricted motion. Its projected energy formula is still a core.
-/

namespace FromAxioms.InvariantFlow
noncomputable section
open Stone Submodule Complex
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : Type*} {F : Flow E} {S : Submodule ℂ E}

def Stable (F : Flow E) (S : Submodule ℂ E) :=
  ∀ t (x : S), F.U t x.val ∈ S

variable (h : Stable F S)

def restrict : Flow S where
  U t := {
    toFun x := ⟨F.U t x.val, h t x⟩
    invFun x := ⟨F.U (-t) x.val, h (-t) x⟩
    left_inv x := Subtype.ext (by change F.U (-t) (F.U t _) = _; rw [← F.add, neg_add_cancel, F.zero])
    right_inv x := Subtype.ext (by change F.U t (F.U (-t) _) = _; rw [← F.add, add_neg_cancel, F.zero])
    map_add' x y := Subtype.ext (map_add (F.U t) x.val y.val)
    map_smul' c x := Subtype.ext (map_smul (F.U t) c x.val)
    norm_map' x := (F.U t).norm_map x.val }
  zero x := Subtype.ext (F.zero x.val)
  add s t x := Subtype.ext (F.add s t x.val)
  strong x := (F.strong x.val).subtype_mk (fun t => h t x)

theorem value (t : ℝ) (x : S) : ((restrict h).U t x).val = F.U t x.val := rfl

variable [S.HasOrthogonalProjection]

theorem commute (x : E) (t : ℝ) :
    (restrict h).U t (S.orthogonalProjectionOnto x) = S.orthogonalProjectionOnto (F.U t x) := by
  apply ext_inner_left ℂ
  intro y
  rw [Stone.move, inner_orthogonalProjectionOnto_eq_of_mem_left,
    inner_orthogonalProjectionOnto_eq_of_mem_left, Stone.move, value]

structure Family (F : Flow E) (J : Type*) where
  a : J → E
  b : J → E
  total : CyclicIsometry.Total a
  deriv : ∀ i, HasDerivAt (fun t => F.U t (a i)) (-I • b i) 0
  invariant : ∀ i t, ∃ j, a j = F.U t (a i)

def project (P : Family F J) : Family (restrict h) J where
  a i := S.orthogonalProjectionOnto (P.a i)
  b i := S.orthogonalProjectionOnto (P.b i)
  total := by
    intro x hx
    apply Subtype.ext
    apply P.total x.val
    intro i
    rw [← inner_orthogonalProjectionOnto_eq_of_mem_right x]
    exact hx i
  deriv i := by
    simp_rw [commute]
    have k := (S.orthogonalProjectionOnto.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      0 (P.deriv i)
    rw [← map_smul]
    exact k
  invariant i t := by
    obtain ⟨j,hj⟩ := P.invariant i t
    refine ⟨j, ?_⟩
    rw [commute, hj]

theorem Family.core [CompleteSpace E] (P : Family F J) :
    (span ℂ (Set.range fun i => (P.a i, P.b i))).topologicalClosure = (generator F).graph :=
  StoneCore.graph_closed_span F _ _ P.total P.deriv P.invariant

end
end FromAxioms.InvariantFlow
