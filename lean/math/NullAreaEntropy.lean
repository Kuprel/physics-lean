import math.NullWeylVariation
import math.NullIntegratedVariation
import math.NullCoherentDomain
import math.NullCanonicalEnergy
import math.ScalarPlaneQNEC
import math.NullRightAlgebra
import math.NullOppositeState
import math.Raychaudhuri

/-!
# Focusing at a stationary cut

Compare the entropy of a disk on the scalar null plane with a two-dimensional
screen transported by geodesic deviation. Use the same affine parameter and
normalize both contributions by their initial areas. The comparison keeps
the tidal trace and the scalar stress separate until the last step.

The scalar calculation is in Minkowski space. Relating the screen curvature
to that stress is an explicit additional hypothesis on the comparison.
-/

namespace Theory.NullStress
noncomputable section
open Filter Topology CutEntropy LightFront ScalarPlane Raychaudhuri
open scoped Real

variable {J J' K : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {C : Cut} {x : State C.space} {z : ℂ} {ℏ m G : ℝ}

/-- The symmetric second difference of the true area ratio is determined
by the tidal trace when the bundle is initially parallel. -/
theorem stationary_area
    (dev : ∀ᶠ t in 𝓝 (0 : ℝ), Deviation J J' K t)
    (det : (J 0).det ≠ 0) (par : deformation J J' 0 = 0) :
    Tendsto (curvature (fun t => (J t).det / (J 0).det)) (𝓝[>] 0)
      (𝓝 (-(K 0).trace)) := by
  have cont : ContinuousAt J 0 := continuousAt_of_hasDerivAt dev.self_of_nhds.velocity
  have ne : ∀ᶠ t in 𝓝 (0 : ℝ), (J t).det ≠ 0 :=
    ((Continuous.matrix_det continuous_id).continuousAt.comp cont).eventually_ne det
  have rate : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (fun u => (J u).det) (expansion J J' t * (J t).det) t := by
    filter_upwards [dev, ne] with t d h
    exact area_rate J J' t d.velocity h
  have acc := ((Raychaudhuri.focusing J J' K dev.self_of_nhds det par).fun_mul
    rate.self_of_nhds).div_const (J 0).det
  rw [expansion_eq_zero_of_parallel J J' par, zero_mul, add_zero,
    mul_div_cancel_right₀ _ det] at acc
  exact curvature_limit (rate.mono fun _ h => h.div_const _) acc

/-- Area entropy of the screen plus vacuum-subtracted field entropy,
each per unit initial area. -/
def areaEntropy (J : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (G ℏ : ℝ)
    (S : ℝ → ℝ → ℝ) (A t : ℝ) : ℝ :=
  (J t).det / (J 0).det / (4 * G * ℏ) + S A t / A

end
end Theory.NullStress
