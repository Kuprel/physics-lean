import math.SpatialSource
import math.ScatteringResponse

/-!
# Evolution with a continuous spatial family of observables

The spatial integral is taken in operator norm. The interaction
picture is only required to be strongly continuous. A pointwise
vacuum error can also be integrated before solving the equation.
-/
namespace Theory.SpatialSource
noncomputable section
set_option autoImplicit false
open MeasureTheory SchrodingerMath ScatteringResponse

variable {X H K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasureSpace X] [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {A : X → H →L[ℂ] H} {B : X → K →L[ℂ] K} {F : Stone.Flow H} {G : Stone.Flow K}
    (J : Source X)

theorem smear_regular (h : Continuous A) : Series.Regular (smear J A) :=
  fun _ => (smear_cont J h).clm_apply continuous_const

theorem smear_apply (h : Continuous A) (t : ℝ) (v : H) :
    smear J A t v = ∫ x, J.val (t,x) • A x v := by
  rw [smear, ContinuousLinearMap.integral_apply (smear_int J h t)]
  simp only [smul_apply]

variable [CompleteSpace H]

theorem smear_error (h : Continuous A) {f : X → ℂ} (hf : Continuous f)
    {g : X → ℝ} (hg : Continuous g) {a : ℝ} {v : H}
    (e : ∀ x, ‖A x v - f x • v‖ ≤ g x * a) (t : ℝ) :
    ‖smear J A t v - smear J f t • v‖ ≤ cost J g t * a := by
  have hi := (ContinuousLinearMap.apply ℂ H v).integrable_comp (smear_int J h t)
  simp only [ContinuousLinearMap.apply_apply, smul_apply] at hi
  rw [smear_apply J h, smear, ← integral_smul_const,
    ← integral_sub hi ((smear_int J hf t).smul_const v), cost, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((cost_int J hg t).mul_const _) (ae_of_all _ fun x => ?_)
  rw [smul_assoc, ← smul_sub, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (e x) (norm_nonneg _)

def functional (F : Stone.Flow H) (A : X → H →L[ℂ] H) (v : H) (J : Source X) :=
  response F (smear J A) v

omit [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)] in
theorem normalized (F : Stone.Flow H) (A : X → H →L[ℂ] H) {v : H} (h : ‖v‖ = 1) :
    functional F A v (silent X) = 1 := by
  have hz : smear (silent X) A = 0 := by ext; simp [smear, silent]
  rw [functional, hz, ScatteringResponse.normalized F h]

variable [CompleteSpace K]

theorem smear_map (ha : Continuous A) (hb : Continuous B) (U : H ≃ₗᵢ[ℂ] K)
    (h : ∀ i x, U (A i x) = B i (U x)) (t : ℝ) (v : H) :
    U (smear J A t v) = smear J B t (U v) := by
  rw [smear_apply J ha, smear_apply J hb]
  change U.toLinearIsometry _ = _
  rw [← LinearIsometry.integral_comp_comm]
  simp only [map_smul, LinearIsometryEquiv.coe_toLinearIsometry, h]

theorem out_map (ha : Continuous A) (hb : Continuous B) (U : H ≃ₗᵢ[ℂ] K)
    (uf : ∀ t x, U (F.U t x) = G.U t (U x)) (ua : ∀ i x, U (A i x) = B i (U x)) (v : H) :
    U (out F (smear J A) v) = out G (smear J B) (U v) := by
  obtain ⟨_,_,h⟩ := covered J
  exact outgoing U (smear_regular J ha) (smear_regular J hb) uf (smear_map J ha hb U ua)
    (smear_off J A h) (smear_off J B h) v

theorem functional_map (ha : Continuous A) (hb : Continuous B) (U : H ≃ₗᵢ[ℂ] K)
    (uf : ∀ t x, U (F.U t x) = G.U t (U x)) (ua : ∀ i x, U (A i x) = B i (U x)) (v : H) :
    functional F A v J = functional G B (U v) J := by
  rw [functional, functional, response, response, ← out_map J ha hb U uf ua, U.inner_map_map]

end
end Theory.SpatialSource
