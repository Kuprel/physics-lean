import FromAxioms.CocycleEnergy

/-!
# From a strip of Laplace amplitudes to weak translation derivatives

The measures below are the translation spectral measures of the
vectors y(s). The only first moment required is the one at s = 0.
-/
namespace FromAxioms.CutEntropy
noncomputable section
open Filter Topology MeasureTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure Orbit (Z : ℝ → UnitaryOp H) (y : ℝ → H) where
  μ : ℝ → Measure ℝ
  finite : ∀ s, IsFiniteMeasure (μ s)
  support : ∀ s, ∀ᵐ p ∂μ s, 0 ≤ p
  re : ∀ s t, (amp (Z t) (y s)).re = ∫ p, Real.cos (p*t) ∂μ s
  im : ∀ s t, (amp (Z t) (y s)).im = ∫ p, Real.sin (p*t) ∂μ s
  base : Integrable (fun p => p) (μ 0)
  δ : ℕ → ℝ
  pos : ∀ n, 0 < δ n
  lim : Tendsto δ atTop (𝓝[>] 0)
  d : ℝ
  width : 0 < d
  F : ℕ → ℂ → ℂ
  hol : ∀ n, DifferentiableOn ℂ (F n) (tube d)
  cap : ∀ n z, z ∈ tube d → ‖F n z‖ ≤ 1
  real_axis : ∀ n (s : ℝ), (F n s - 1)/(δ n:ℂ) =
    -((∫ p, laplaceSlope (δ n) p ∂μ s : ℝ):ℂ)

theorem Orbit.energy {Z : ℝ → UnitaryOp H} {y : ℝ → H} (O : Orbit Z y) (s : ℝ) :
    Energy Z (y s) (∫ p, p ∂O.μ s) := by
  let := O.finite
  exact Energy.spectral (orbit_moment O.support O.base O.pos O.lim O.width
    O.hol O.cap O.real_axis s) (O.re s) (O.im s)

end
end FromAxioms.CutEntropy
