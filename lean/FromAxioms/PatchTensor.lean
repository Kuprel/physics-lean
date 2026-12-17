import FromAxioms.PatchProduct
import FromAxioms.WeylVacuum

/-!
# Constructing the patch Hilbert product

Complete the algebraic tensor product in its Hilbert norm. A total
family with the split Gaussian two-point kernel in any other Hilbert
space identifies the resulting product uniquely on the Weyl vectors.
-/

namespace FromAxioms.NullPatch
noncomputable section
open UniformSpace CyclicIsometry WeylVacuum WedgeCorrelation WedgeTest
open scoped InnerProductSpace TensorProduct
variable {H G E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev Tensor (H G : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] := Completion (H ⊗[ℂ] G)

def tensorPair : H →L[ℂ] G →L[ℂ] Tensor H G :=
  ((TensorProduct.mk ℂ H G).compr₂ Completion.toComplₗᵢ.toLinearMap).mkContinuous₂ 1
    (fun x y => by
      change ‖(↑(x ⊗ₜ[ℂ] y) : Tensor H G)‖ ≤ _
      rw [Completion.norm_coe,TensorProduct.norm_tmul,one_mul])

def tensor (H G : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] : Product H G (Tensor H G) where
  pair := tensorPair
  gram x y u v := (Completion.inner_coe (𝕜:=ℂ) (x ⊗ₜ[ℂ] y) (u ⊗ₜ[ℂ] v)).trans
    (TensorProduct.inner_tmul ℂ x u y v)
  total := by
    intro w hw
    have h (x : Tensor H G) : ⟪x,w⟫_ℂ = 0 := by
      refine Completion.denseRange_coe.induction_on x
        (isClosed_eq (continuous_id.inner continuous_const) continuous_const) ?_
      intro p
      change ⟪(↑p : Tensor H G),w⟫_ℂ = 0
      induction p using TensorProduct.induction_on with
      | zero => rw [Completion.coe_zero,inner_zero_left]
      | tmul x y => exact hw (x,y)
      | add p q a b => rw [Completion.coe_add,inner_add_left,a,b,add_zero]
    exact inner_self_eq_zero.mp (h w)

def Product.transport (P : Product H G E) {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (U : E ≃ₗᵢ[ℂ] F) : Product H G F where
  pair := ((ContinuousLinearMap.compL ℂ G E F)
    U.toContinuousLinearEquiv.toContinuousLinearMap).comp P.pair
  gram x y u v := (U.inner_map_map (P.pair x y) (P.pair u v)).trans (P.gram x y u v)
  total := by
    intro w hw
    apply U.symm.injective
    rw [map_zero]
    refine P.total _ (fun z => ?_)
    rw [← U.inner_map_map,U.apply_symm_apply]
    exact hw z

variable [CompleteSpace H] [CompleteSpace G] [CompleteSpace E]
    {S D : Spectrum} (V : Vacuum S H) (R : Vacuum D G)

theorem of_split_kernel (w : Test × Test → E) (tot : Total w)
    (k : ∀ f g, ⟪w f,w g⟫_ℂ = overlap S f.1 g.1 * overlap D f.2 g.2) :
    ∃ P : Product H G E, ∀ f g, P.pair (vector V f) (vector R g) = w (f,g) := by
  let P := tensor H G
  let v := fun f : Test × Test => P.pair (vector V f.1) (vector R f.2)
  have tv : Total v := P.total_pair V.cyclic R.cyclic
  obtain ⟨U,e⟩ := extension v w tv (fun f g => by
    simp only [v,P.gram,gram,k])
  have onto : Function.Surjective U := by
    change Function.Surjective U.toLinearMap
    apply LinearMap.range_eq_top.mp
    exact full tot U.isometry.isClosedEmbedding.isClosed_range (fun f => ⟨v f,e f⟩)
  exact ⟨P.transport (LinearIsometryEquiv.ofSurjective U onto),fun f g => e (f,g)⟩

end
end FromAxioms.NullPatch
