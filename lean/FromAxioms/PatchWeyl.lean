import FromAxioms.PatchProduct
import FromAxioms.NullWedgeCuts

/-!
# The scalar Weyl algebra of a patch and its complement

Take two independent Gaussian vacuum representations. Both enter
the cut algebra. Only the first will be translated.
-/
namespace FromAxioms.NullPatch
noncomputable section
open WedgeTest WedgeCorrelation WeylVacuum CutEntropy CyclicIsometry
open scoped InnerProductSpace ComplexConjugate
variable {H G E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S D : Spectrum} (V : Vacuum S H) (R : Vacuum D G) (P : Product H G E)

theorem cancel (f : Test) : V.W (-f) * V.W f = 1 := by
  have hi := Complex.conj_eq_iff_im.mp (hermitian S f f).symm
  rw [V.weyl,neg_add_cancel,V.unit,factor,neg_left,Complex.neg_im,hi]
  simp

def unitary (f : Test) : UnitaryOp H := by
  let u : H ≃ₗ[ℂ] H := {
    toLinearMap := (V.W f).toLinearMap
    invFun := V.W (-f)
    left_inv := fun x => by
      change V.W (-f) (V.W f x) = x
      rw [← mul_apply_eq_comp,cancel,one_apply_eq_self]
    right_inv := fun x => by
      change V.W f (V.W (-f) x) = x
      have h := cancel V (-f)
      rw [neg_neg] at h
      rw [← mul_apply_eq_comp,h,one_apply_eq_self] }
  refine u.isometryOfInner fun x y => ?_
  change ⟪V.W f x,V.W f y⟫_ℂ = ⟪x,y⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
    V.adj,← mul_apply_eq_comp,cancel,one_apply_eq_self]

def W (f : Test × Test) : E →L[ℂ] E :=
  (P.join (unitary V f.1) (unitary R f.2)).toContinuousLinearEquiv.toContinuousLinearMap

theorem action (f : Test × Test) (x : H) (y : G) :
    W V R P f (P.pair x y) = P.pair (V.W f.1 x) (R.W f.2 y) :=
  P.join_pair (unitary V f.1) (unitary R f.2) x y

theorem adj (f : Test × Test) : star (W V R P f) = W V R P (-f) := by
  apply P.ext
  intro x y
  apply sub_eq_zero.mp
  apply P.total
  rintro ⟨u,v⟩
  simp only [inner_sub_right,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,action,P.gram,Prod.fst_neg,Prod.snd_neg,
    ← V.adj,← R.adj,sub_self]

theorem generators : DoubleCommutant.Family (W V R P) := by
  refine ⟨⟨0,P.ext fun x y => ?_⟩,fun f => ⟨-f,adj V R P f⟩,?_⟩
  · rw [action,Prod.fst_zero,Prod.snd_zero,V.unit,R.unit,one_apply_eq_self,
      one_apply_eq_self,one_apply_eq_self]
  intro f g
  refine ⟨factor S f.1 g.1 * factor D f.2 g.2,f+g,P.ext fun x y => ?_⟩
  rw [mul_apply_eq_comp,action,action,smul_apply,action,← mul_apply_eq_comp,
    ← mul_apply_eq_comp,V.weyl,R.weyl,smul_apply,smul_apply,map_smul P.pair,smul_apply,
    map_smul,smul_smul]
  rfl

def right := VacuumAlgebra.algebra (generators V R P)

theorem total : Total (fun f => W V R P f (P.pair V.Ω R.Ω)) := by
  simp only [action]
  exact P.total_pair V.cyclic R.cyclic

omit [CompleteSpace E] in
theorem norm_vacuum : ‖P.pair V.Ω R.Ω‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜:=ℂ),P.gram,inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K,NullWedge.norm_vacuum V,NullWedge.norm_vacuum R]
  simp

end
end FromAxioms.NullPatch
