import FromAxioms.BeamFlux

/-!
# Integrating the scattering probability over impact parameter

On an incoming energy chart, the S-matrix rule supplies (2π)⁴
times the conserving delta and the matrix element. At fixed total
momentum and final coordinates this leaves a transverse Fourier
transform. Use L² Plancherel to integrate its squared norm over the
physical impact plane. In particular there is no square of a delta.
-/
namespace FromAxioms.PacketScattering
noncomputable section
open Real Set Filter MeasureTheory Topology
open scoped InnerProductSpace FourierTransform

abbrev Beam := Lp ℂ 2 (volume : Measure Plane)

theorem integrated_square (f : Beam) : (∫ x, ‖f x‖^2) = ‖f‖^2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_pow]
  refine Eq.trans ?_ (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f)
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards with x
  rw [Complex.ofReal_pow,inner_self_eq_norm_sq_to_K]
  rfl

/-- Mathlib's transform uses exp(−2π i u·ξ), so ξ = b/(2π). -/
def impact (f : Beam) (b : Plane) := (𝓕 f) ((2*π)⁻¹ • b)

theorem impact_area (f : Beam) :
    (∫ b, ‖impact f b‖^2) = (2*π)^2 * (∫ u, ‖f u‖^2) := by
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure Plane)
    (fun x : Plane => ‖(𝓕 f) x‖^2) (2*π)⁻¹ (hR := by positivity)
  refine h.trans ?_
  rw [inv_pow,inv_inv,
    finrank_euclideanSpace_fin,smul_eq_mul,integrated_square,Lp.norm_fourier_eq,integrated_square]

def kernel (F : Plane → ℝ) (ψ A : Plane → ℂ) (u : Plane) :=
  ((2*π)^4 * incoming (F u) : ℝ) • (ψ u * A u)

def weight (F : ℝ) (ψ : ℂ) := incoming F * ‖ψ‖^2
def differential (F ρ : ℝ) (A : ℂ) := (2*π)^4 * ρ * ‖A‖^2 / F

theorem density (F ρ : ℝ) (ψ A : ℂ) :
    ρ * ((2*π)^2 * ‖((2*π)^4 * incoming F : ℝ) • (ψ * A)‖^2) =
      weight F ψ * differential F ρ A := by
  rw [norm_smul,mul_pow ‖_‖ ‖_‖,Real.norm_eq_abs,sq_abs,norm_mul,mul_pow ‖ψ‖ ‖A‖]
  unfold incoming weight differential
  by_cases h : F = 0
  · simp [h,incoming]
  unfold incoming
  field_simp

theorem integrate_impact {F : Plane → ℝ} {ψ A : Plane → ℂ}
    (h : MemLp (kernel F ψ A) 2 volume) (ρ : ℝ) :
    ρ * (∫ b, ‖impact (h.toLp _) b‖^2) =
      ∫ u, weight (F u) (ψ u) * differential (F u) ρ (A u) := by
  rw [impact_area,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with u hu
  rw [hu]
  exact density _ _ _ _


end
end FromAxioms.PacketScattering
