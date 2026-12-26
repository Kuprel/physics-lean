import math.PositiveGenerator
import math.FockMotion

/-!
# Generator of an invariant sector of an occupation space

An isometric embedding into a diagonal motion gives the whole domain
and the energy formula. The embedding need not be onto. The ambient
energy may be negative on coordinates absent from the sector.
-/
namespace Theory.TimeEdge
noncomputable section
set_option autoImplicit false
open DiagonalEnergy Stone
open scoped InnerProductSpace

variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Flow H} (E : J → ℝ) (U : H →ₗᵢ[ℂ] Space J)
    (h : ∀ t x, U (F.U t x) = FockMotion.flow E t (U x))

include h

omit [CompleteSpace H] in
theorem eigen_coordinates (x : (generator F).domain) (j : J) :
    U (generator F x) j = (E j : ℂ) * U x.val j := by
  let L := (lp.evalCLM ℂ (fun _ : J => ℂ) 2 j).comp U.toContinuousLinearMap
  have d := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (at_zero F x)
  change HasDerivAt (fun t => U (F.U t x.val) j) (U (-Complex.I • generator F x) j) 0 at d
  simp only [h,FockMotion.flow_apply,map_smul,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul] at d
  have k := (QuantumField.phase_derivative ((hasDerivAt_id' (0:ℝ)).mul_const (-E j))).mul_const
    (U x.val j)
  apply mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero)
  refine (d.unique k).trans ?_
  simp [QuantumField.phase]
  ring

theorem domain_iff_energy (x : H) :
    x ∈ (generator F).domain ↔ U x ∈ (energy E).domain := by
  constructor
  · intro hx
    change Memℓp (fun j => (E j : ℂ) * U x j) 2
    have e := eigen_coordinates E U h ⟨x,hx⟩
    rw [← show (U (generator F ⟨x,hx⟩) : J → ℂ) = fun j => (E j : ℂ) * U x j from funext e]
    exact (lp.memℓp (U (generator F ⟨x,hx⟩)))
  · intro hx
    let V := U.toContinuousLinearMap.adjoint
    have inv (y : H) : V (U y) = y := by
      refine ext_inner_right ℂ fun z => ?_
      unfold V
      rw [ContinuousLinearMap.adjoint_inner_left]
      exact U.inner_map_map _ _
    have d := (V.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      (FockMotion.schrodinger E ⟨U x,hx⟩ 0)
    change DifferentiableAt ℝ (fun t => F.U t x) 0
    have e : (fun t => F.U t x) = fun t => V (FockMotion.flow E t (U x)) :=
      funext fun t => (inv _).symm.trans (congrArg V (h t x))
    rw [e]
    exact d.differentiableAt

omit [CompleteSpace H] in
theorem positive_of_support (hp : ∀ (x : H) (j : J), U x j ≠ 0 → 0 ≤ E j) :
    Positive F := by
  intro x
  rw [← U.inner_map_map]
  have d := (lp.hasSum_inner (𝕜 := ℂ) (U (generator F x)) (U x.val)).mapL Complex.reCLM
  refine d.nonneg fun j => ?_
  change 0 ≤ (⟪U (generator F x) j, U x.val j⟫_ℂ).re
  rw [eigen_coordinates E U h x j]
  by_cases hz : U x.val j = 0
  · simp [hz]
  rw [← smul_eq_mul,inner_smul_left,inner_self_eq_norm_sq_to_K]
  simp only [Complex.conj_ofReal, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (hp x.val j hz) (sq_nonneg _)

end
end Theory.TimeEdge
