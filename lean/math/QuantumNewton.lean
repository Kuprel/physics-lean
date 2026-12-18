import math.GravityExpansion
import math.LogarithmicTail

/-!
# The leading long-range quantum correction in scattering normalization

The threshold matching rule identifies the constant part of the
two-particle discontinuity with the logarithm. The potential is minus
the Born-subtracted amplitude. The loop expansion is in natural units
until the last step.
-/
namespace Theory.GravityCut
noncomputable section
open Real Filter Topology MeasureTheory FourierTransform QEDCoulomb
open scoped SchwartzMap

/-- Two identical intermediate gravitons, external-state normalization,
two scalar Compton vertices and massless two-body phase space.
The sign in the potential cancels that in the discontinuity.
Divide by 2π for the logarithm. -/
def normalization (G u v : ℝ) :=
  (1/2) * (1/(4*u*v)) * (32*π*G*u^2/4) * (32*π*G*v^2/4) * (1/(8*π)) / (2*π)

def subtracted (G u v z : ℝ) := normalization G u v *
  (cut (tau u z) (tau v z) - 2*scaled u v 0/z^3 - deriv (deriv (scaled u v)) 0 / z)

theorem matching {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (G : ℝ) :
    Tendsto (subtracted G u v) (𝓝[>] 0) (𝓝 (G^2*u*v*(41/5))) := by
  have t := (finite_part hu hv).const_mul (2*normalization G u v)
  rw [show 2*normalization G u v = G^2*u*v by unfold normalization; field_simp; ring] at t
  refine t.congr fun z => ?_
  unfold subtracted
  rw [show G^2*u*v = 2*normalization G u v by unfold normalization; field_simp; ring]
  ring

def tree (G u v r : ℝ) := -G*u*v/r
def relative (G ℏ c r : ℝ) := 41*G*ℏ/(10*π*c^3*r^2)

/-- Any logarithm matched to the scalar two-graviton cut has this
noncontact potential. The one-loop term carries ℏ/c³ in SI units. -/
theorem potential {u v G L r μ : ℝ} (hu : 0 < u) (hv : 0 < v)
    (matched : Tendsto (subtracted G u v) (𝓝[>] 0) (𝓝 L)) (ℏ c : ℝ)
    {φ : 𝓢(Space, ℂ)} (hr : 0 < r) (h : ∀ x, ‖x‖ < r → φ x = 0) (hμ : 0 < μ) :
    (∫ k, (ℏ/c^3*L * log ((2*π*‖k‖)^2/μ^2)) • (𝓕 φ) k) =
      ∫ x, (tree G u v ‖x‖ * relative G ℏ c ‖x‖) • φ x := by
  have e := tendsto_nhds_unique matched (matching hu hv G)
  simp only [mul_smul (ℏ/c^3*L)]
  rw [integral_smul,LogarithmicPole.rescale hμ hr h,← integral_smul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [smul_smul]
  congr 1
  rw [e,LogarithmicPole.cube,tree,relative]
  ring

end
end Theory.GravityCut
