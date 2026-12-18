import math.GravityLinks
import math.GasReadings
import math.SpectralBounds

/-!
# Heat on tangent pencils and curvature

On a pencil parallel at the reference point, the first-order expansion
is minus the null Ricci contraction times affine distance. Use the
constant term of the stress on the same pencil. Agreement of heat and
area on these profiles determines the traceless field equation. It
leaves the coefficient of the metric undetermined.
-/
namespace Theory.HorizonResponse
noncomputable section
open Horizon Raychaudhuri Real LightSheets GasFlux MeasureTheory
open scoped Matrix.Norms.Operator

variable {G h : ℝ} {R T : Form}

/-- The temperature factor and the quarter-area coefficient are explicit. -/
def test (h G : ℝ) (R T : Form) (k : Fin 4 → ℝ) :=
  PremiseLinks.LocalHeat h (1 / (4 * h * G)) 1 (fun s => -quad R k * s) (fun _ => quad T k)

theorem test_iff (hh : h ≠ 0) (hg : G ≠ 0) (k : Fin 4 → ℝ) :
    test h G R T k ↔ quad R k = (8 * π * G) * quad T k := by
  constructor
  · intro lab
    exact (clausius_with_quarter_area (fun s => -quad R k * s) (fun _ => quad T k)
      (quad R k) 1 h G (by simp) (by simpa using (hasDerivAt_id' (0:ℝ)).const_mul (-quad R k))
      (Filter.Eventually.of_forall fun _ => by fun_prop)
      (Filter.Eventually.of_forall fun _ => continuousAt_const) one_ne_zero hh hg lab).symm
  · intro eq
    refine Filter.Eventually.of_forall (clausius_holds_in_linear_model _ _ _ _ _ ?_)
    have hp := Real.pi_ne_zero
    rw [eq]
    field_simp
    ring

theorem field_iff (hh : h ≠ 0) (hg : G ≠ 0) (hr : R.IsSymm) (ht : T.IsSymm) :
    (∀ k, IsLightRay k → test h G R T k) ↔ ∃ f : ℝ, R - (8 * π * G) • T = f • eta := by
  constructor
  · exact fun tests => einstein_up_to_metric R T hr ht _
      (fun k hk => (test_iff hh hg k).mp (tests k hk))
  · rintro ⟨f,e⟩ k hk
    exact (test_iff hh hg k).mpr (light_ray_relation _ _ _ _ e k hk)

variable {P : Type*} [MeasurableSpace P]

theorem stress_symmetric (μ : Measure P) (p : P → BoltzmannCollision.Four) (f : P → ℝ) :
    (stress μ p f).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [stress,Matrix.of_apply]
  simp_rw [mul_comm (lower _ j) (lower _ i)]

theorem gas_source (μ : Measure P) (p : P → BoltzmannCollision.Four) (f : P → ℝ)
    (hh : h ≠ 0) (hg : G ≠ 0) {S : Tensor} (hr : RiemannSymmetries S)
    (lab : ∀ k, IsLightRay k → test h G (contraction S) (stress μ p f) k) :
    ∃ a : ℝ, contraction S - (8 * π * G) • stress μ p f = a • eta :=
  (field_iff hh hg (GravityLinks.contraction_symm hr) (stress_symmetric μ p f)).mp lab

end
end Theory.HorizonResponse
