import math.SpatialScattering

/-!
# Comparing sources through a Hilbert-space embedding

Surjectivity is unnecessary if an isometric embedding intertwines
the free and driven operators on all input states. This allows
finite truncations to be compared inside a common Hilbert space.
-/
namespace Theory.SpatialSource
noncomputable section
set_option autoImplicit false
open MeasureTheory ScatteringResponse SchrodingerMath SchrodingerMath.Series
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : H →ₗᵢ[ℂ] K)

theorem embed_solution {A : ℝ → H →L[ℂ] H} {B : ℝ → K →L[ℂ] K} (h : Regular A)
    (e : ∀ t x, U (A t x) = B t (U x)) (a : ℝ) (x : H) (t : ℝ) :
    U (solution A a x t) = solution B a (U x) t := by
  have d (k : ℕ) (s : ℝ) : U (term A a x k s) = term B a (U x) k s := by
    induction k generalizing s with
    | zero => rfl
    | succ k ih =>
      rw [term,term,← LinearIsometry.intervalIntegral_comp_comm]
      apply intervalIntegral.integral_congr
      intro u _
      exact (e _ _).trans (congrArg (B u) (ih u))
  have p := ((summable a x h t).hasSum.mapL U.toContinuousLinearMap)
  change HasSum (fun k => U (term A a x k t)) (U (solution A a x t)) at p
  simp_rw [d] at p
  exact p.tsum_eq.symm

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasureSpace X] [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)]
    {F : Stone.Flow H} {G : Stone.Flow K} {A : X → H →L[ℂ] H} {B : X → K →L[ℂ] K}
    (J : Source X)

theorem embed_out (ha : Continuous A) (hb : Continuous B)
    (uf : ∀ t x, U (F.U t x) = G.U t (U x)) (ua : ∀ i x, U (A i x) = B i (U x)) (v : H) :
    U (out F (smear J A) v) = out G (smear J B) (U v) := by
  obtain ⟨r,_,h⟩ := covered J
  rw [at_radius F _ (smear_regular J ha) (smear_off J A h),
    at_radius G _ (smear_regular J hb) (smear_off J B h),evolve,evolve]
  apply embed_solution U (ScatteringResponse.regular _ _ (smear_regular J ha))
  have s (t : ℝ) (x : H) : U (smear J A t x) = smear J B t (U x) := by
    rw [smear_apply J ha,smear_apply J hb,← LinearIsometry.integral_comp_comm]
    simp only [map_smul,ua]
  intro t x
  simp only [pulse_apply,map_smul,uf,s]

theorem embed_functional (ha : Continuous A) (hb : Continuous B)
    (uf : ∀ t x, U (F.U t x) = G.U t (U x)) (ua : ∀ i x, U (A i x) = B i (U x)) (v : H) :
    functional F A v J = functional G B (U v) J := by
  rw [functional,functional,response,response,← embed_out U J ha hb uf ua,U.inner_map_map]

end
end Theory.SpatialSource
