import FromAxioms.LightFrontTensor

/-!
# Lifting transverse operators

An isometry on either variable extends from products to the full
wave-function space. Its adjoint also acts on just that variable.
-/
namespace FromAxioms.LightFront
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open CyclicIsometry

variable {X Y : Type*} [MeasureSpace X] [MeasureSpace Y]
    [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure Y)]

variable [TopologicalSpace.SeparableSpace (Waves Y)]

theorem tensor_clm {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (A B : Waves (X × Y) →L[ℂ] Z)
    (h : ∀ a b, A (tensor a b) = B (tensor a b)) (x : Waves (X × Y)) : A x = B x := by
  have e := full (tensor_total (X:=X) (Y:=Y)) (S := LinearMap.eqLocus A.toLinearMap B.toLinearMap)
    (isClosed_eq A.continuous B.continuous) (fun i => h i.1 i.2)
  exact show x ∈ LinearMap.eqLocus A.toLinearMap B.toLinearMap from e.symm ▸ Submodule.mem_top

theorem tensor_inner_ext {x y : Waves (X × Y)}
    (h : ∀ a b, ⟪tensor a b,x⟫_ℂ = ⟪tensor a b,y⟫_ℂ) : x = y :=
  sub_eq_zero.mp (tensor_total (x-y) (fun _ => by rw [inner_sub_right,h,sub_self]))

variable (A : Waves X →ₗᵢ[ℂ] Waves X) (B : Waves Y →ₗᵢ[ℂ] Waves Y)

theorem lift_exists : ∃ T : Waves (X × Y) →ₗᵢ[ℂ] Waves (X × Y),
    ∀ a b, T (tensor a b) = tensor (A a) (B b) := by
  obtain ⟨T,h⟩ := extension (fun i : Waves X × Waves Y => tensor i.1 i.2)
    (fun i => tensor (A i.1) (B i.2)) tensor_total (fun i j => by
      rw [tensor_inner,tensor_inner,LinearIsometry.inner_map_map,LinearIsometry.inner_map_map])
  exact ⟨T,fun a b => h (a,b)⟩

def lift : Waves (X × Y) →ₗᵢ[ℂ] Waves (X × Y) := (lift_exists A B).choose

theorem lift_tensor (a : Waves X) (b : Waves Y) :
    lift A B (tensor a b) = tensor (A a) (B b) := (lift_exists A B).choose_spec _ _

def liftUnitary (C : Waves X ≃ₗᵢ[ℂ] Waves X) (D : Waves Y ≃ₗᵢ[ℂ] Waves Y) :
    Waves (X × Y) ≃ₗᵢ[ℂ] Waves (X × Y) :=
  LinearIsometryEquiv.ofSurjective (lift C.toLinearIsometry D.toLinearIsometry) (by
    intro x
    refine ⟨lift C.symm.toLinearIsometry D.symm.toLinearIsometry x,?_⟩
    exact determine tensor_total
      (A:=(lift C.toLinearIsometry D.toLinearIsometry).comp
        (lift C.symm.toLinearIsometry D.symm.toLinearIsometry))
      (B:=LinearIsometry.id) (fun i => by
        change lift C.toLinearIsometry D.toLinearIsometry
          (lift C.symm.toLinearIsometry D.symm.toLinearIsometry (tensor i.1 i.2)) = tensor i.1 i.2
        rw [lift_tensor,lift_tensor]
        change tensor (C (C.symm i.1)) (D (D.symm i.2)) = tensor i.1 i.2
        rw [C.apply_symm_apply,D.apply_symm_apply]) x)

theorem liftUnitary_tensor (C : Waves X ≃ₗᵢ[ℂ] Waves X) (D : Waves Y ≃ₗᵢ[ℂ] Waves Y)
    (a : Waves X) (b : Waves Y) :
    liftUnitary C D (tensor a b) = tensor (C a) (D b) := lift_tensor _ _ _ _

def dual {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →ₗᵢ[ℂ] E) : E →L[ℂ] E := ContinuousLinearMap.adjoint T.toContinuousLinearMap

theorem inner_dual {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →ₗᵢ[ℂ] E) (x y : E) : ⟪x,dual T y⟫_ℂ = ⟪T x,y⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

theorem dual_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →ₗᵢ[ℂ] E) (x : E) : dual T (T x) = x := by
  apply ext_inner_left ℂ
  intro y
  rw [inner_dual,LinearIsometry.inner_map_map]

theorem dual_tensor (a : Waves X) (b : Waves Y) :
    dual (lift A B) (tensor a b) = tensor (dual A a) (dual B b) := by
  apply tensor_inner_ext
  intro f g
  rw [inner_dual,lift_tensor,tensor_inner,tensor_inner,inner_dual,inner_dual]

theorem tensor_snd_add (a : Waves X) (b c : Waves Y) :
    tensor a (b+c) = tensor a b + tensor a c := by
  apply tensor_inner_ext
  intro f g
  rw [inner_add_right,tensor_inner,tensor_inner,tensor_inner,inner_add_right,mul_add]

end
end FromAxioms.LightFront
