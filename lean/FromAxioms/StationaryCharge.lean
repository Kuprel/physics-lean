import FromAxioms.HorizonVariation

/-!
# Stationary Hamiltonian variations

Let A be the space of fields, B, C, D the spaces of two-, three-
and four-forms and X the vector fields. At a solution, evaluate the
covariant phase-space identities on a linearized solution h. Use the
linearized Noether equation d δQ = δ(Θ(£ξ φ) − ιξ L), naturality of Θ,
the on-shell first variation of L and Cartan's identity. For an exact
symmetry it follows that δQ − ιξ Θ is closed. Stokes then identifies its
integrals at the two ends of a slice. The asymptotic charges use their
Hamiltonian definitions. No classification of the black holes is used.
-/
namespace FromAxioms.StationaryCharge
open MeasureTheory
noncomputable section

variable {A B C D X Y : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  [AddCommGroup C] [Module ℝ C] [AddCommGroup D] [Module ℝ D] [AddCommGroup X] [Module ℝ X]

structure Bulk (A B C D X : Type) [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C] [AddCommGroup D] [Module ℝ D] [AddCommGroup X] [Module ℝ X] where
  d₂ : B →ₗ[ℝ] C
  d₃ : C →ₗ[ℝ] D
  ι₃ : X →ₗ[ℝ] C →ₗ[ℝ] B
  ι₄ : X →ₗ[ℝ] D →ₗ[ℝ] C
  lie : X →ₗ[ℝ] C →ₗ[ℝ] C
  action : X →ₗ[ℝ] A →ₗ[ℝ] A
  cartan : ∀ ξ ω, lie ξ ω = d₂ (ι₃ ξ ω) + ι₄ ξ (d₃ ω)
  field : A
  h : A
  theta : A →ₗ[ℝ] C
  dTheta : A →ₗ[ℝ] A →ₗ[ℝ] C
  natural : ∀ ξ u, lie ξ (theta u) = dTheta (action ξ field) u + theta (action ξ u)
  dL : D
  euler : dL = d₃ (theta h)
  dQ : X →ₗ[ℝ] B
  noether : ∀ ξ, d₂ (dQ ξ) = dTheta h (action ξ field) + theta (action ξ h) - ι₄ ξ dL
  dFlux : B
  maxwell : d₂ dFlux = 0

namespace Bulk
variable (P : Bulk A B C D X)

def boundary : X →ₗ[ℝ] B := P.dQ - P.ι₃.flip (P.theta P.h)

theorem closed {ξ : X} (h : P.action ξ P.field = 0) :
    P.d₂ (P.boundary ξ) = 0 := by
  change P.d₂ (P.dQ ξ - P.ι₃ ξ (P.theta P.h)) = 0
  have n := P.natural ξ P.h
  rw [h,map_zero,LinearMap.zero_apply,zero_add] at n
  rw [map_sub,P.noether,h,map_zero,zero_add,← n,P.cartan,P.euler]
  abel

end Bulk

variable [MeasurableSpace Y]

structure Slice (P : Bulk A B C D X) (μ : Measure Y) where
  infinity : B →ₗ[ℝ] ℝ
  horizon : B →ₗ[ℝ] (Y → ℝ)
  interior : C →ₗ[ℝ] ℝ
  stokes : ∀ b, interior (P.d₂ b) = infinity b - ∫ y, horizon b y ∂μ

namespace Slice
variable {μ : Measure Y} {P : Bulk A B C D X} (S : Slice P μ)

def hamiltonian : X →ₗ[ℝ] ℝ := S.infinity.comp P.boundary

theorem transport (b : B) (hb : P.d₂ b = 0) :
    S.infinity b = ∫ y, S.horizon b y ∂μ := by
  have h := S.stokes b
  rwa [hb,map_zero,eq_comm,sub_eq_zero] at h

theorem generator (t ψ : X) (Ω : ℝ) (h : P.action (t+Ω • ψ) P.field = 0) :
    S.hamiltonian t + Ω * S.hamiltonian ψ =
      ∫ y, S.horizon (P.boundary (t+Ω • ψ)) y ∂μ := by
  rw [← S.transport _ (P.closed h)]
  exact (show S.hamiltonian (t+Ω • ψ) =
    S.hamiltonian t + Ω * S.hamiltonian ψ by simp).symm

end Slice
end
end FromAxioms.StationaryCharge
