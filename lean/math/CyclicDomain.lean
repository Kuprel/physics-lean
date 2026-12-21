import math.CyclicIsometry

/-!
# Identifying cyclic Hilbert spaces and their algebraic domains

An equality of word Gram matrices determines a unitary. Its restriction
to the span is algebraic, so unbounded operators on that domain can be
compared on words. Bounded operators agree everywhere as soon as their
actions agree on the words.
-/
namespace Theory.CyclicDomain
noncomputable section
set_option autoImplicit false
open CyclicIsometry Submodule Set
open scoped InnerProductSpace

variable {H K I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

structure Presents (D : Submodule ℂ H) (v : I → D) : Prop where
  dense : Dense (D : Set H)
  span_eq : span ℂ (Set.range fun i => (v i).val) = D

variable {D : Submodule ℂ H} {E : Submodule ℂ K} {v : I → D} {w : I → E}
  (a : Presents D v) (b : Presents E w)

include a in
theorem Presents.generates : span ℂ (Set.range v) = ⊤ :=
  (span_range_subtype_eq_top_iff D (fun i => (v i).property)).mpr a.span_eq

include a in
theorem Presents.total : Total (fun i => (v i).val) := by
  intro x h
  have e : ∀ y ∈ D, ⟪y,x⟫_ℂ = 0 := by
    rw [← a.span_eq]
    intro y hy
    induction hy using span_induction with
    | mem y hy => obtain ⟨i,rfl⟩ := hy; exact h i
    | zero => exact inner_zero_left _
    | add _ _ _ _ p q => rw [inner_add_left,p,q,zero_add]
    | smul _ _ _ p => rw [inner_smul_left,p,mul_zero]
  have r : EqOn (fun y => ⟪y,x⟫_ℂ) (fun _ => 0) (D : Set H) := fun _ hy => e _ hy
  exact inner_self_eq_zero.mp (r.closure (continuous_id'.inner continuous_const)
    continuous_const (a.dense x))

include a b in
theorem unitary [CompleteSpace H] [CompleteSpace K]
    (g : ∀ i j, ⟪(v i).val,(v j).val⟫_ℂ = ⟪(w i).val,(w j).val⟫_ℂ) :
    ∃! V : H ≃ₗᵢ[ℂ] K, ∀ i, V (v i).val = (w i).val := by
  obtain ⟨L,h⟩ := extension _ _ a.total g
  have s : Function.Surjective L := LinearMap.range_eq_top.mp
    (full b.total (S := LinearMap.range L.toLinearMap) L.isometry.isClosedEmbedding.isClosed_range
      (fun i => ⟨_,h i⟩))
  let V := LinearIsometryEquiv.ofSurjective L s
  refine ⟨V,h,fun W e => ?_⟩
  exact LinearIsometryEquiv.ext (determine a.total
    (A := W.toLinearIsometry) (B := V.toLinearIsometry) (fun i => (e i).trans (h i).symm))

variable {V : H ≃ₗᵢ[ℂ] K} (m : ∀ i, V (v i).val = (w i).val)

include a b m in
theorem carries : D.map V.toLinearEquiv.toLinearMap = E := by
  have q : V.toLinearEquiv.toLinearMap '' (Set.range fun i => (v i).val) =
      Set.range (fun i => (w i).val) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext m)
  exact (congrArg (Submodule.map V.toLinearEquiv.toLinearMap) a.span_eq.symm).trans
    ((Submodule.map_span _ _).trans (by rw [q,b.span_eq]))

def restrict (a : Presents D v) (b : Presents E w)
    (m : ∀ i, V (v i).val = (w i).val) : D ≃ₗ[ℂ] E :=
  (V.toLinearEquiv.submoduleMap D).trans (LinearEquiv.ofEq _ _ (carries a b m))

theorem restrict_val (x : D) : (restrict a b m x).val = V x.val := rfl

theorem restrict_apply (i : I) : restrict a b m (v i) = w i := Subtype.ext (m i)

theorem on_domain (P : D →ₗ[ℂ] D) (Q : E →ₗ[ℂ] E)
    (h : ∀ i, V (P (v i)).val = (Q (w i)).val) (x : D) :
    restrict a b m (P x) = Q (restrict a b m x) := by
  have e : (restrict a b m).toLinearMap.comp P = Q.comp (restrict a b m).toLinearMap := by
    apply LinearMap.ext_on_range a.generates
    intro i
    change restrict a b m (P (v i)) = Q (restrict a b m (v i))
    rw [restrict_apply]
    exact Subtype.ext (h i)
  exact DFunLike.congr_fun e x

include a m in
theorem bounded (P : H →L[ℂ] H) (Q : K →L[ℂ] K)
    (h : ∀ i, V (P (v i).val) = Q (w i).val) (x : H) :
    V (P x) = Q (V x) := by
  have e : V.toContinuousLinearEquiv.toContinuousLinearMap.comp P =
      Q.comp V.toContinuousLinearEquiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on (s := Set.range fun i => (v i).val)
    · rw [a.span_eq]
      exact a.dense
    rintro _ ⟨i,rfl⟩
    exact (h i).trans (congrArg Q (m i).symm)
  exact DFunLike.congr_fun e x

theorem diagonal (V : H ≃ₗᵢ[ℂ] K) (P : H →L[ℂ] H) (Q : K →L[ℂ] K)
    (e : ∀ x, ⟪x,P x⟫_ℂ = ⟪V x,Q (V x)⟫_ℂ) (x : H) :
    V (P x) = Q (V x) := by
  let S := V.symm.toLinearEquiv.toLinearMap.comp (Q.toLinearMap.comp V.toLinearEquiv.toLinearMap)
  have q : P.toLinearMap = S := by
    apply (ext_inner_map _ _).mp
    intro y
    change ⟪P y,y⟫_ℂ = ⟪V.symm (Q (V y)),y⟫_ℂ
    rw [← V.inner_map_map (V.symm _),V.apply_symm_apply,← inner_conj_symm, e,inner_conj_symm]
  exact V.eq_symm_apply.mp (DFunLike.congr_fun q x)

end
end Theory.CyclicDomain
