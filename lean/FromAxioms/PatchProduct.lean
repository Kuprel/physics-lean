import FromAxioms.CyclicFlow
import FromAxioms.CutBalance

/-!
# Independent action on the two parts of a null surface

A Hilbert tensor product is characterized here by the inner product
and totality of elementary tensors. Extend pairs of isometries from
these tensors. In particular the two factors may have different flows.
-/
namespace FromAxioms.NullPatch
noncomputable section
open CyclicIsometry CutEntropy Stone
open scoped InnerProductSpace

structure Product (H G E : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  pair : H →L[ℂ] G →L[ℂ] E
  gram : ∀ x y u v, ⟪pair x y,pair u v⟫_ℂ = ⟪x,u⟫_ℂ * ⟪y,v⟫_ℂ
  total : Total (fun z : H × G => pair z.1 z.2)

namespace Product

variable {H G E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : Product H G E)

theorem total_pair [CompleteSpace H] [CompleteSpace G] {I J : Type*}
    {a : I → H} {b : J → G} (ha : Total a) (hb : Total b) :
    Total (fun z : I × J => P.pair (a z.1) (b z.2)) := by
  intro w hw
  apply P.total
  rintro ⟨x,y⟩
  have h (i : I) : (P.pair (a i)).adjoint w = 0 := by
    apply hb
    intro j
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact hw (i,j)
  have k : (P.pair.flip y).adjoint w = 0 := by
    apply ha
    intro i
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪P.pair (a i) y,w⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_right,h,inner_zero_right]
  change ⟪P.pair.flip y x,w⟫_ℂ = 0
  rw [← ContinuousLinearMap.adjoint_inner_right,k,inner_zero_right]

theorem ext {L R : E →L[ℂ] E}
    (h : ∀ x y, L (P.pair x y) = R (P.pair x y)) : L = R := by
  have e := full P.total (S:=LinearMap.eqLocus L.toLinearMap R.toLinearMap)
    (isClosed_eq L.continuous R.continuous) (fun z => h z.1 z.2)
  exact ContinuousLinearMap.ext fun x =>
    (show x ∈ LinearMap.eqLocus L.toLinearMap R.toLinearMap by rw [e]; exact Submodule.mem_top)

theorem extend (A : UnitaryOp H) (B : UnitaryOp G) :
    ∃ U : UnitaryOp E, ∀ x y, U (P.pair x y) = P.pair (A x) (B y) := by
  obtain ⟨T,h⟩ := extension _ (fun z : H × G => P.pair (A z.1) (B z.2)) P.total
    (fun i j => by simp only [P.gram,LinearIsometryEquiv.inner_map_map])
  have sur : Function.Surjective T := by
    change Function.Surjective T.toLinearMap
    apply LinearMap.range_eq_top.mp
    apply full P.total T.isometry.isClosedEmbedding.isClosed_range
    rintro ⟨x,y⟩
    refine ⟨P.pair (A.symm x) (B.symm y),?_⟩
    simpa only [LinearIsometryEquiv.apply_symm_apply] using! h (A.symm x,B.symm y)
  exact ⟨LinearIsometryEquiv.ofSurjective T sur,fun x y => h (x,y)⟩

def join (A : UnitaryOp H) (B : UnitaryOp G) := (P.extend A B).choose

theorem join_pair (A : UnitaryOp H) (B : UnitaryOp G) (x : H) (y : G) :
    P.join A B (P.pair x y) = P.pair (A x) (B y) := (P.extend A B).choose_spec _ _

theorem eq_unitary {A B : UnitaryOp E}
    (h : ∀ x y, A (P.pair x y) = B (P.pair x y)) (z : E) : A z = B z :=
  determine P.total (A:=A.toLinearIsometry) (B:=B.toLinearIsometry) (fun i => h i.1 i.2) z

def flow (A : Flow H) (B : Flow G) : Flow E where
  U t := P.join (A.U t) (B.U t)
  zero := by
    refine P.eq_unitary (B:=LinearIsometryEquiv.refl ℂ E) (fun x y => ?_)
    rw [P.join_pair,A.zero,B.zero]
    rfl
  add t u := by
    refine P.eq_unitary (B:=(P.join (A.U u) (B.U u)).trans
      (P.join (A.U t) (B.U t))) (fun x y => ?_)
    rw [LinearIsometryEquiv.trans_apply,P.join_pair,P.join_pair,P.join_pair,A.add,B.add]
  strong := by
    refine CyclicFlow.strong _ P.total ?_
    rintro s ⟨x,y⟩ ⟨u,v⟩
    simp only [P.join_pair,P.gram]
    exact (continuous_const.inner (A.strong u)).mul (continuous_const.inner (B.strong v))

end Product
end
end FromAxioms.NullPatch
