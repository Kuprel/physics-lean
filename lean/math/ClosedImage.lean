import math.CyclicIsometry

/-!
# Extending an algebraic correspondence in two Hilbert spaces

Take the closed images of two linear parametrizations. A bijection
matching all inner products extends uniquely to a unitary, even if
these parametrizations have kernels.
-/
namespace Theory.ClosedImage
noncomputable section
set_option autoImplicit false
open CyclicIsometry
open scoped InnerProductSpace

variable {V W H K : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]

abbrev space (j : V →ₗ[ℂ] H) := (LinearMap.range j).topologicalClosure

def put (j : V →ₗ[ℂ] H) : V →ₗ[ℂ] space j :=
  j.codRestrict _ (fun v => (LinearMap.range j).le_topologicalClosure ⟨v,rfl⟩)

theorem put_val (j : V →ₗ[ℂ] H) (v : V) : (put j v).val = j v := rfl

theorem put_inner (j : V →ₗ[ℂ] H) (v w : V) : ⟪put j v, put j w⟫_ℂ = ⟪j v,j w⟫_ℂ := rfl

theorem dense (j : V →ₗ[ℂ] H) : DenseRange (put j) := by
  intro x
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
    Set.mem_preimage, ← Set.range_comp]
  exact x.property

theorem total (j : V →ₗ[ℂ] H) : Total (put j) := by
  intro x h
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  have sub : closure (LinearMap.range j : Set H) ⊆ {y | ⟪y, x.val⟫_ℂ = 0} :=
    closure_minimal (by rintro _ ⟨v,rfl⟩; exact h v)
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
  exact sub x.property

variable [CompleteSpace H] [CompleteSpace K]

theorem lift (j : V →ₗ[ℂ] H) (k : W →ₗ[ℂ] K) (F : V ≃ₗ[ℂ] W)
    (h : ∀ v w, ⟪j v,j w⟫_ℂ = ⟪k (F v), k (F w)⟫_ℂ) :
    ∃! T : space j ≃ₗᵢ[ℂ] space k, ∀ v, T (put j v) = put k (F v) := by
  obtain ⟨L,e⟩ := extension (put j) (fun v => put k (F v)) (total j) h
  have onto : Function.Surjective L := by
    suffices LinearMap.range L.toLinearMap = ⊤ from LinearMap.range_eq_top.mp this
    apply full (total k) L.isometry.isClosedEmbedding.isClosed_range
    intro w
    obtain ⟨v,rfl⟩ := F.surjective w
    exact ⟨_,e v⟩
  let T := LinearIsometryEquiv.ofSurjective L onto
  refine ⟨T,e,fun S hS => ?_⟩
  apply LinearIsometryEquiv.ext
  exact determine (total j) (A := S.toLinearIsometry) (B := T.toLinearIsometry)
    (fun v => (hS v).trans (e v).symm)

end
end Theory.ClosedImage
