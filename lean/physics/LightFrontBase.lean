import math.LightFrontBase
import physics.LightFrontPosition

/-!
# The closed real light-front space in position coordinates

The boost acts on the longitudinal coordinate alone. Real isometries
of the transverse space and their adjoints preserve the geometric
subspace, by the boost characterization.
-/
namespace Theory.LightFront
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

namespace Channel
variable {S : Set Plane} (A : Channel S) (B : Channel Sᶜ)

theorem extend_base {x : One} (h : x ∈ base) : A.extend x ∈ base :=
  preserves A.extend.toContinuousLinearMap A.extend_U A.extend_star h

theorem pull_base {x : One} (h : x ∈ base) : dual A.extend x ∈ base :=
  preserves (dual A.extend) A.pull_U A.pull_star h

end Channel

end
end Theory.LightFront
