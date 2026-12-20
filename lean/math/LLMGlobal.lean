import math.LLMCoordinates
import math.LLMMetric

/-!
# Global product line element as a limit of oscillator vacuum data

The base coordinates use the disk of unit radius. The global sphere
angle ψ and disk angle φ satisfy φ = ψ+t. We compute the pullback on
all velocities and the large-n limit of the metric prescription. No
claim of a regular finite-n solution at y = 0 is used.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false
open Filter Topology Real

/-- The squared speeds on the two unit three-spheres are l and r. -/
def global (ρ θ dt u v w l r : ℝ) :=
  -(cosh ρ)^2 * dt^2 + u^2 + sinh ρ ^ 2 * l + v^2 + cos θ ^ 2 * w^2 + sin θ ^ 2 * r

def pull (f : ℂ → ℝ) (ρ θ φ dt u v w l r : ℝ) :=
  ansatz f (polarPoint (radius ρ θ) φ) (altitude ρ θ) dt
    (polarSpeed (radius ρ θ) φ (dr ρ θ u v) (w+dt)) (dh ρ θ u v) l r

theorem polar_connection {s y A B : ℝ} (φ : ℝ)
    (p : Chart (polarPoint s φ) y A B) (hy : 0 < y) (ds dφ : ℝ) :
    oneForm (polarPoint s φ) y (polarSpeed s φ ds dφ) = (1-A)*dφ/(A+B) := by
  have h := p.planar
  rw [polar_sq] at h
  rw [p.oneForm_eq hy, polar_pair, h]
  have hA := p.posA
  have hB := p.posB
  field_simp

theorem cancel_cross {A B : ℝ} (h : 0 < A+B) (dt u v w l r : ℝ) :
    -(A+B)*(dt + (1-A)*(w+dt)/(A+B))^2 +
      ((A+B)*(u^2+v^2) + (1-A)*(1+B)*(w+dt)^2)/(A+B) + B*l + A*r =
    -(1+B)*dt^2 + u^2 + B*l + v^2 + (1-A)*w^2 + A*r := by
  field_simp
  ring

theorem disk_global {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < sin θ) (φ dt u v w l r : ℝ) :
    pull black ρ θ φ dt u v w l r = global ρ θ dt u v w l r := by
  have p := global_chart hρ hθ φ
  have hy : 0 < altitude ρ θ := mul_pos (sinh_pos_iff.mpr hρ) hθ
  have h := p.planar
  rw [polar_sq] at h
  rw [pull, p.line hy, polar_connection φ p hy, polar_speed, add_right_comm (dr ρ θ u v ^ 2),
    base_square, mul_pow (radius ρ θ), h, cancel_cross (add_pos p.posA p.posB), global,
    Real.cosh_sq', Real.cos_sq']

theorem vacuum_global {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < sin θ) (φ dt u v w l r : ℝ) :
    Tendsto (fun n => pull (scaled n) ρ θ φ dt u v w l r) atTop
      (𝓝 (global ρ θ dt u v w l r)) := by
  rw [← disk_global hρ hθ φ]
  have hy : 0 < altitude ρ θ := mul_pos (sinh_pos_iff.mpr hρ) hθ
  exact ansatz_limit _ hy dt _ _ l r

end
end Theory.Droplet
