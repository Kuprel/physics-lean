import math.CornerHessian
import physics.CornerMixing
import physics.CornerQuadratic

/-!
# The second variation of a smooth invariant level

Each ray sees the corresponding coefficient of the Hessian. Invariance
under the rotation forces those coefficients to be independent of
direction on the unit circle.
-/
namespace Theory.SelfDualCorner
noncomputable section
set_option autoImplicit false
open Filter Topology Set

variable {f : ℂ → ℝ} {H : Hessian}

theorem Second.zero_gradient (d : Second f H)
    (a : ∀ᶠ z in 𝓝 (0:ℂ), f (rotate z) = f z) :
    fderiv ℝ f 0 = 0 :=
  stationary (d.first.self_of_nhds.hasFDerivAt) a

theorem Second.round (d : Second f H)
    (a : ∀ᶠ z in 𝓝 (0:ℂ), f (rotate z) = f z) (z : ℂ) :
    quadratic H z = radial H * ‖z‖^2 := by
  apply invariant_quadratic H _ z
  intro y
  refine tendsto_nhds_unique (d.ray (rotate y)) ((d.ray y).congr' ?_)
  filter_upwards [(approach y).eventually a] with t h
  have r : t • rotate y = rotate (t • y) := by rw [rotate,rotate,mul_smul_comm]
  rw [r,h,d.zero_gradient a]
  simp

end
end Theory.SelfDualCorner
