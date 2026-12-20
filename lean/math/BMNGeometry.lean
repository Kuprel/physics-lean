import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Zooming in on a null orbit of AdS₅ × S⁵
-/
namespace Theory.PlaneWave
noncomputable section
set_option autoImplicit false

open Real Filter Topology

/-- Squared speed on a cone with radial velocity d and angular speed w on
the unit sphere. The time plane of the anti-de Sitter embedding has two
negative signs. -/
def polar (r d w : ℝ) := d^2 + r^2*w^2

def ambient (R ρ θ t φ h k a b : ℝ) :=
  -polar (R*cosh ρ) (R*sinh ρ*h) t +
    polar (R*sinh ρ) (R*cosh ρ*h) a +
    polar (R*cos θ) (-R*sin θ*k) φ +
    polar (R*sin θ) (R*cos θ*k) b

theorem shells (R ρ θ : ℝ) :
    -(R*cosh ρ)^2 + (R*sinh ρ)^2 = -R^2 ∧
    (R*cos θ)^2 + (R*sin θ)^2 = R^2 := by
  constructor
  · rw [mul_pow,mul_pow,cosh_sq]
    ring
  · linear_combination R^2 * sin_sq_add_cos_sq θ

def product (R ρ θ t φ h k a b : ℝ) :=
  R^2*(-cosh ρ^2*t^2 + h^2 + sinh ρ^2*a^2 + k^2 + cos θ^2*φ^2 + sin θ^2*b^2)

theorem induced (R ρ θ t φ h k a b : ℝ) :
    ambient R ρ θ t φ h k a b = product R ρ θ t φ h k a b := by
  unfold ambient polar product
  linear_combination R^2*h^2 * cosh_sq ρ + R^2*k^2 * sin_sq_add_cos_sq θ

/-- The velocities of the two light cone coordinates are u,v. The two
angular speeds on the transverse three-spheres are a,b. -/
def zoom (R r y u v h k a b : ℝ) :=
  ambient R (r/R) (y/R) (u+v/R^2) (u-v/R^2) (h/R) (k/R) a b

def wave (r y u v h k a b : ℝ) :=
  -4*u*v - (r^2+y^2)*u^2 + h^2 + k^2 + r^2*a^2 + y^2*b^2

theorem cancel {R : ℝ} (hR : R ≠ 0) (r y u v h k a b : ℝ) :
    zoom R r y u v h k a b =
    -4*u*v + h^2 + k^2 + (R*sinh (r/R))^2*(a^2-(u+v/R^2)^2) +
      (R*sin (y/R))^2*(b^2-(u-v/R^2)^2) := by
  rw [zoom,induced,product,cosh_sq,show cos (y/R)^2 = 1 - sin (y/R)^2 by
    linear_combination sin_sq_add_cos_sq (y/R)]
  field_simp
  ring

theorem scale_limit {f : ℝ → ℝ} (hf : HasDerivAt f 1 0) (hz : f 0 = 0) (x : ℝ) :
    Tendsto (fun R : ℝ => R*f (x/R)) atTop (𝓝 x) := by
  have d : HasDerivAt (fun z : ℝ => f (x*z)) x 0 := by
    simpa [Function.comp_def] using! (show HasDerivAt f 1 (x*0) by simpa using hf).comp 0
      ((hasDerivAt_id' (0:ℝ)).const_mul x)
  simpa [Function.comp_def,hz,div_eq_mul_inv] using
    d.tendsto_slope_zero_right.comp (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ))

theorem metric_limit (r y u v h k a b : ℝ) :
    Tendsto (fun R => zoom R r y u v h k a b) atTop (𝓝 (wave r y u v h k a b)) := by
  have s := scale_limit (f := sinh) (by simpa using hasDerivAt_sinh 0) sinh_zero r
  have t := scale_limit (f := sin) (by simpa using hasDerivAt_sin 0) sin_zero y
  have l : Tendsto (fun R : ℝ => v/R^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  have c (z : ℝ) : Tendsto (fun _ : ℝ => z) atTop (𝓝 z) := tendsto_const_nhds
  have lim := ((c (-4*u*v+h^2+k^2)).add ((s.pow 2).mul
    ((c (a^2)).sub (((c u).add l).pow 2)))).add ((t.pow 2).mul
    ((c (b^2)).sub (((c u).sub l).pow 2)))
  rw [show wave r y u v h k a b =
    -4*u*v+h^2+k^2+r^2*(a^2-(u+0)^2)+y^2*(b^2-(u-0)^2) by unfold wave; ring]
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  exact (cancel hR.ne' r y u v h k a b).symm

end
end Theory.PlaneWave
