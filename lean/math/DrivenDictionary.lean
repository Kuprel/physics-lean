import math.SqueezeHamiltonian
import math.HamiltonianDictionary

/-!
# Transport of strong trajectories

This comparison uses the domains of all three operators at every
time. It also applies to non-vacuum initial conditions whenever
strong solutions exist.
-/
namespace Theory.HamiltonianDictionary
noncomputable section
set_option autoImplicit false
open Squeezing Stone
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {F : Flow H} {G : Flow K}
  {A B : H →ₗ.[ℂ] H} {C D : K →ₗ.[ℂ] K} {T : H ≃ₗᵢ[ℂ] K}

theorem Conjugates.reverse (h : Conjugates A C T) : Conjugates C A T.symm := by
  intro x y
  simpa using (h (T.symm x) (T.symm y)).symm

theorem send_driven (e : Conjugates (generator F) (generator G) T)
    (u : Conjugates A C T) (d : Conjugates B D T) {J : ℝ → ℂ} {ψ : ℝ → H}
    (h : Driven F A.graph B.graph J ψ) : Driven G C.graph D.graph J (T ∘ ψ) := by
  intro t
  obtain ⟨a,x,y,ha,hx,hy,g⟩ := h t
  refine ⟨_,_,_,(e _ _).mp ha,(u _ _).mp hx,(d _ _).mp hy,?_⟩
  have k := ((T.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt
    (x := ψ t)).comp_hasDerivAt t g
  apply k.congr_deriv
  change T _ = _
  rw [map_smul,map_add,map_add,map_smul,map_smul]

theorem driven_iff (e : Conjugates (generator F) (generator G) T)
    (u : Conjugates A C T) (d : Conjugates B D T) (J : ℝ → ℂ) (ψ : ℝ → H) :
    Driven F A.graph B.graph J ψ ↔ Driven G C.graph D.graph J (T ∘ ψ) := by
  refine ⟨send_driven e u d,fun h => ?_⟩
  have p := send_driven e.reverse u.reverse d.reverse h
  rw [← Function.comp_assoc,show T.symm ∘ T = id from funext T.symm_apply_apply] at p
  exact p

end
end Theory.HamiltonianDictionary
