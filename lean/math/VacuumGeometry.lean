import math.ProductQuadric

/-!
# From filled oscillator states to the product of two quadrics

For every differentiable path in the interior chart, feed the actual
rescaled finite-rank occupations to the integral and metric formulas.
The limit agrees with the quadratic form on the velocities in the
independently constructed AdS time cover and unit five-sphere.

This uses the classical metric prescription. It does not identify a
finite-rank quantum theory of gravity.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false
open Real Filter Topology PoincareAdS

structure Path where
  time : ℝ → ℝ
  rho : ℝ → ℝ
  theta : ℝ → ℝ
  psi : ℝ → ℝ
  left : ℝ → Four
  right : ℝ → Four
  left_unit : ∀ s, spaceSq (left s) = 1
  right_unit : ∀ s, spaceSq (right s) = 1

namespace Path

def angle (g : Path) (s : ℝ) := g.psi s + g.time s

def point (g : Path) (s : ℝ) :=
  (polarPoint (radius (g.rho s) (g.theta s)) (g.angle s), altitude (g.rho s) (g.theta s))

def ads (g : Path) (s : ℝ) := adsPoint (g.time s) (g.rho s) (g.left s)
def sphere (g : Path) (s : ℝ) := spherePoint (g.psi s) (g.theta s) (g.right s)

def test (g : Path) (f : ℂ → ℝ) (s : ℝ) :=
  ansatz f (g.point s).1 (g.point s).2 (deriv g.time s) (deriv g.point s).1
    (deriv g.point s).2 (spaceSq (deriv g.left s)) (spaceSq (deriv g.right s))

def product (g : Path) (s : ℝ) := quad (deriv g.ads s) + sphereSq (deriv g.sphere s)

theorem image (g : Path) (s : ℝ) :
    g.ads s = (projection 3 (show (0:ℝ) < 1 by norm_num)
      (g.time s, sinh (g.rho s) • g.left s)).val ∧ sphereSq (g.sphere s) = 1 :=
  ⟨(ads_lift _ _ (g.left_unit s)).symm, on_sphere _ _ (g.right_unit s)⟩

structure Interior (g : Path) (s : ℝ) : Prop where
  time : DifferentiableAt ℝ g.time s
  rho : DifferentiableAt ℝ g.rho s
  theta : DifferentiableAt ℝ g.theta s
  psi : DifferentiableAt ℝ g.psi s
  left : DifferentiableAt ℝ g.left s
  right : DifferentiableAt ℝ g.right s
  radial : 0 < g.rho s
  angular : 0 < sin (g.theta s)

variable {g : Path} {s : ℝ} (h : Interior g s)
include h

theorem Interior.ads_deriv :
    HasDerivAt g.ads (adsVelocity (g.time s) (g.rho s) (deriv g.time s) (deriv g.rho s)
      (g.left s) (deriv g.left s)) s :=
  (polar_deriv h.rho.hasDerivAt.cosh h.time.hasDerivAt).prodMk
    (h.rho.hasDerivAt.sinh.smul h.left.hasDerivAt)

theorem Interior.sphere_deriv :
    HasDerivAt g.sphere (sphereVelocity (g.psi s) (g.theta s) (deriv g.psi s)
      (deriv g.theta s) (g.right s) (deriv g.right s)) s :=
  (polar_deriv h.theta.hasDerivAt.cos h.psi.hasDerivAt).prodMk
    (h.theta.hasDerivAt.sin.smul h.right.hasDerivAt)

theorem Interior.base_deriv :
    HasDerivAt g.point
      (polarSpeed (radius (g.rho s) (g.theta s)) (g.angle s)
        (dr (g.rho s) (g.theta s) (deriv g.rho s) (deriv g.theta s))
        (deriv g.psi s + deriv g.time s),
        dh (g.rho s) (g.theta s) (deriv g.rho s) (deriv g.theta s)) s :=
  Droplet.base_deriv h.rho.hasDerivAt h.theta.hasDerivAt (h.psi.hasDerivAt.add h.time.hasDerivAt)

theorem disk_product : g.test black s = g.product s := by
  have e := induced (g.time s) (g.rho s) (g.psi s) (g.theta s) (deriv g.time s)
    (deriv g.rho s) (deriv g.theta s) (deriv g.psi s)
    (deriv g.left s) (deriv g.right s) (g.left_unit s) (g.right_unit s)
    (four_normal h.left.hasDerivAt g.left_unit) (four_normal h.right.hasDerivAt g.right_unit)
  rw [test, h.base_deriv.deriv, product, h.ads_deriv.deriv, h.sphere_deriv.deriv,
    e, ← disk_global h.radial h.angular (g.angle s)]
  rfl

theorem vacuum_product :
    Tendsto (fun n => g.test (scaled n) s) atTop (𝓝 (g.product s)) := by
  rw [← disk_product h]
  have hy : 0 < (g.point s).2 := mul_pos (sinh_pos_iff.mpr h.radial) h.angular
  exact ansatz_limit (g.point s).1 hy _ _ _ _ _

end Path
end
end Theory.Droplet
