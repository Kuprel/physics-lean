import math.PeriodicEnergyTest
import math.UncutTower

/-!
# A finite-time mismatch of fixed size

For every proposed linear isometry from the free tower there is a
unit vector of energy n+1 and a time during the first period at which
the squared time-intertwining error is exactly two.
-/
noncomputable section
set_option autoImplicit false
open Submodule Module Real
namespace Theory.EnergyMultiplicities

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem missed_direction (U : E →ₗᵢ[ℂ] H) (P : Submodule ℂ E) (Q : Submodule ℂ H)
    [FiniteDimensional ℂ Q] (d : finrank ℂ Q < finrank ℂ P) :
    ∃ x ∈ P, ‖x‖ = 1 ∧ U x ∈ Qᗮ := by
  let A := Q.orthogonalProjectionOnto.toLinearMap.comp (U.toLinearMap.comp P.subtype)
  have bad : ¬ Function.Injective A :=
    fun h => (not_le.mpr d) (LinearMap.finrank_le_finrank_of_injective h)
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot'] at bad
  push Not at bad
  obtain ⟨x,hx,ne⟩ := bad
  have nz : ‖x.val‖ ≠ 0 := norm_ne_zero_iff.mpr (fun e => ne (Subtype.ext e))
  have miss : U x.val ∈ Qᗮ := by
    apply (starProjection_apply_eq_zero_iff Q).mp
    exact congrArg Subtype.val hx
  refine ⟨(‖x.val‖:ℂ)⁻¹ • x.val,P.smul_mem _ x.property,?_,?_⟩
  · rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,inv_mul_cancel₀ nz]
  · rw [map_smul]
    exact Qᗮ.smul_mem _ miss

theorem intertwining_error [CompleteSpace H] {F : Stone.Flow E} {G : Stone.Flow H}
    (U : E →ₗᵢ[ℂ] H) (turn : ∀ y, G.U (2*π) y = y) (p : ℕ)
    [FiniteDimensional ℂ (level G p)] (d : finrank ℂ (level G p) < finrank ℂ (level F p)) :
    ∃ x ∈ level F p, ‖x‖ = 1 ∧ ∃ t ∈ Set.Icc (0:ℝ) (2*π),
      ‖U (F.U t x) - G.U t (U x)‖ ^ 2 = 2 := by
  obtain ⟨x,hx,nx,e⟩ := missed_direction U _ _ d
  obtain ⟨t,ht,f⟩ := separation turn p e ((U.norm_map x).trans nx)
  exact ⟨x,hx,nx,t,ht,by rw [hx,map_smul,f]⟩

end Theory.EnergyMultiplicities
namespace Theory.MatrixOscillator.TraceBasis
open EnergyMultiplicities DiagonalEnergy

theorem uncut_error {n : ℕ} [NeZero n] (U : Space Uncut →ₗᵢ[ℂ] MatrixSpace n) :
    ∃ x ∈ level tower (↑(n+1 : ℕ) : ℝ), ‖x‖ = 1 ∧ ∃ t ∈ Set.Icc (0:ℝ) (2*π),
      ‖U (tower.U t x) - (matrixFlow n).U t (U x)‖ ^ 2 = 2 :=
  intertwining_error U (full_turn total_states state_level) (n+1)
    (by rw [mismatch]; omega)

end Theory.MatrixOscillator.TraceBasis
end
