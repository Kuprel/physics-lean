import math.CornerHessian
import math.CornerSharp

/-!
# Sharp quadratic descent for a stationary three-branch envelope

The largest uniform rate of descent, as a supremum, is the negative
of the orbit curvature. A higher-order remainder may rule out equality.
-/
namespace Theory.SelfDualCorner
noncomputable section
set_option autoImplicit false
open Filter Topology

variable {f : ℂ → ℝ} {H : Hessian} {c : ℝ}

theorem Second.ray_above (d : Second f H) (s : fderiv ℝ f 0 = 0)
    {z : ℂ} (a : -c < quadratic H z) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, f 0 - c*t^2 < f (t • z) := by
  filter_upwards [self_mem_nhdsWithin,(d.ray z).eventually (lt_mem_nhds a)] with t p u
  have q : 0 < t := p
  change -c < _ / t^2 at u
  rw [s,zero_apply,mul_zero,sub_zero,lt_div_iff₀ (by positivity)] at u
  linarith

end
end Theory.SelfDualCorner
