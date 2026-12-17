import FromAxioms.LightFrontChannel

/-!
# The closed real light-front space in position coordinates

The boost acts on the longitudinal coordinate alone. Real isometries
of the transverse space and their adjoints preserve the geometric
subspace, by the boost characterization.
-/
namespace FromAxioms.LightFront
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open WedgeWave WedgeTest WedgeCorrelation LightFrontShell ModularStrip

def base : Submodule ℝ One :=
  (wedgeSpace 0).comap (FT.toLinearEquiv.toLinearMap.restrictScalars ℝ)

theorem base_closed : IsClosed (base : Set One) := (wedge_closed 0).preimage FT.continuous

theorem base_mem (m : ℝ) (x : One) : x ∈ base ↔ FT x ∈ wedgeSpace m := by
  rw [independent m 0]
  rfl

theorem ψ_mem (m : ℝ) (f : Test) : ψ m f ∈ base := by
  rw [base_mem m,ψ,FT.apply_symm_apply]
  exact ket_mem m f

theorem ψ_dense (m : ℝ) : closure (range (ψ m)) = base := by
  refine Set.Subset.antisymm (closure_minimal ?_ base_closed) ?_
  · rintro _ ⟨f,rfl⟩
    exact ψ_mem m f
  intro x hx
  have h : FT x ∈ closure (range (ket m)) := (base_mem m x).mp hx
  have c : closure (range (ket m)) ⊆ FT.symm ⁻¹' closure (range (ψ m)) := by
    refine closure_minimal ?_ (isClosed_closure.preimage FT.symm.continuous)
    rintro _ ⟨f,rfl⟩
    exact subset_closure (mem_range_self (f:=ψ m) f)
  simpa only [mem_preimage,FT.symm_apply_apply] using c h

theorem position_condition (x : One) : x ∈ base ↔
    ∀ y : One, Boundary (fun t => ⟪y,U t x⟫_ℂ) (fun t => ⟪y,U t (star x)⟫_ℂ) := by
  rw [base_mem 0,mem_iff]
  constructor
  · intro h y
    simpa only [FT_real,FT_U,LinearIsometryEquiv.inner_map_map] using h (FT y)
  rintro h y
  obtain ⟨a,rfl⟩ := FT.surjective y
  simpa only [FT_real,FT_U,LinearIsometryEquiv.inner_map_map] using h a

theorem preserves (A : One →L[ℂ] One) (a : ∀ t x, U t (A x) = A (U t x))
    (b : ∀ x, star (A x) = A (star x)) {x : One} (h : x ∈ base) : A x ∈ base := by
  rw [position_condition] at h ⊢
  intro y
  simpa only [b,a,ContinuousLinearMap.adjoint_inner_left] using
    h (ContinuousLinearMap.adjoint A y)

theorem star_transfer (x y : One) : ⟪x,star y⟫_ℂ = ⟪y,star x⟫_ℂ := by
  simpa only [star_star] using star_inner (star x) y

namespace Channel
variable {S : Set Plane} (A : Channel S) (B : Channel Sᶜ)

def extend : One →ₗᵢ[ℂ] One := lift LinearIsometry.id A.R

theorem extend_tensor (a : Longitudinal) (b : K) :
    A.extend (tensor a b) = tensor a (A.R b) := lift_tensor _ _ _ _

theorem pull_tensor (a : Longitudinal) (b : K) :
    dual A.extend (tensor a b) = tensor a (dual A.R b) := by
  apply tensor_inner_ext
  intro f g
  rw [inner_dual,extend_tensor,tensor_inner,tensor_inner,inner_dual]

theorem extend_star (x : One) : star (A.extend x) = A.extend (star x) := by
  refine conjugate_ext A.extend A.extend (fun a b => ?_) x
  rw [extend_tensor,star_tensor,A.real,star_tensor,extend_tensor]

theorem pull_star (x : One) : star (dual A.extend x) = dual A.extend (star x) := by
  apply ext_inner_left ℂ
  intro y
  rw [star_transfer,inner_dual,star_transfer (A.extend y),extend_star]
  exact ContinuousLinearMap.adjoint_inner_left _ _ _

theorem extend_U (t : ℝ) (x : One) : U t (A.extend x) = A.extend (U t x) := by
  refine CyclicIsometry.determine tensor_total (A:=(U t).comp A.extend)
    (B:=A.extend.comp (U t)) (fun i => ?_) x
  change U t (A.extend (tensor i.1 i.2)) = A.extend (U t (tensor i.1 i.2))
  rw [extend_tensor,U_tensor,U_tensor,extend_tensor]

theorem pull_U (t : ℝ) (x : One) : U t (dual A.extend x) = dual A.extend (U t x) := by
  apply ext_inner_left ℂ
  intro y
  rw [← U_move,inner_dual,inner_dual,← U_move,extend_U]

theorem extend_along (r : ℝ) (x : One) :
    along r (A.extend x) = A.extend (along r x) := by
  refine CyclicIsometry.determine tensor_total (A:=(along r).toLinearIsometry.comp A.extend)
    (B:=A.extend.comp (along r).toLinearIsometry) (fun i => ?_) x
  change along r (A.extend (tensor i.1 i.2)) = A.extend (along r _)
  rw [extend_tensor,along_tensor,along_tensor,extend_tensor]

theorem extend_base {x : One} (h : x ∈ base) : A.extend x ∈ base :=
  preserves A.extend.toContinuousLinearMap A.extend_U A.extend_star h

theorem pull_base {x : One} (h : x ∈ base) : dual A.extend x ∈ base :=
  preserves (dual A.extend) A.pull_U A.pull_star h

theorem decomposition (hs : MeasurableSet S) (x : One) :
    A.extend (dual A.extend x) + B.extend (dual B.extend x) = x := by
  refine tensor_clm
    ((A.extend.toContinuousLinearMap.comp (dual A.extend)) +
      B.extend.toContinuousLinearMap.comp (dual B.extend))
    (ContinuousLinearMap.id ℂ One) (fun a b => ?_) x
  change A.extend (dual A.extend (tensor a b)) + B.extend (dual B.extend (tensor a b)) =
    tensor a b
  rw [pull_tensor,pull_tensor,extend_tensor,extend_tensor,← tensor_snd_add,cover A B hs]

theorem orthogonal (x y : One) : ⟪A.extend x,B.extend y⟫_ℂ = 0 := by
  have eq : dual A.extend (B.extend y) = 0 := by
    refine tensor_clm ((dual A.extend).comp B.extend.toContinuousLinearMap)
      (0 : One →L[ℂ] One) (fun a b => ?_) y
    change dual A.extend (B.extend (tensor a b)) = 0
    rw [extend_tensor,pull_tensor,cross A B]
    apply tensor_inner_ext
    intro f g
    rw [tensor_inner,inner_zero_right,inner_zero_right,mul_zero]
  rw [← inner_dual,eq,inner_zero_right]

end Channel

end
end FromAxioms.LightFront
