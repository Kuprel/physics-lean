import math.ProductQuadric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A spherical D3 probe on the unit product geometry

At the center of AdS the brane wraps the second unit three-sphere
with scale r = sin θ. Use an orthonormal frame for its three spatial
directions. The angular velocities are v in θ and w in ψ. Inputs
are the probe DBI plus Wess–Zumino prescription, N for tension
times unit three-sphere volume, and the sphere flux with coefficient
four in units of the background radius.
-/
namespace Theory.Giant
noncomputable section
set_option autoImplicit false
open Real Droplet PoincareAdS Matrix

def lapseSq (r v w : ℝ) := 1-v^2-(1-r^2)*w^2

def world (r v w : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  diagonal ![-lapseSq r v w,r^2,r^2,r^2]

theorem pullback (t ψ θ dt v w : ℝ) {p q : Four} (b : Four)
    (hp : spaceSq p = 1) (hq : spaceSq q = 1) (hb : dot q b = 0) :
    quad (adsVelocity t 0 dt 0 p 0) +
      sphereSq (sphereVelocity ψ θ (w*dt) (v*dt) q b) =
        -lapseSq (sin θ) v w * dt^2 + sin θ ^ 2 * spaceSq b := by
  rw [induced _ _ _ _ _ _ _ _ _ _ hp hq (by simp [dot]) hb]
  simp only [Droplet.global,cosh_zero,sinh_zero,cos_sq',lapseSq]
  ring

theorem diagonal_form (r v w : ℝ) (u : Fin 4 → ℝ) :
    ∑ i, u i * (world r v w *ᵥ u) i =
      -lapseSq r v w * u 0 ^ 2 + r^2 * (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := by
  simp [world,Fin.sum_univ_four,mulVec_diagonal]
  ring

theorem volume_sq (r v w : ℝ) :
    -(world r v w).det = r^6 * lapseSq r v w := by
  rw [world,det_diagonal,Fin.prod_univ_four]
  change -(-lapseSq r v w * r^2 * r^2 * r^2) = _
  ring

theorem volume {r v w : ℝ} (hr : 0 ≤ r) :
    √(-(world r v w).det) = r^3 * √(lapseSq r v w) := by
  rw [volume_sq,show r^6 = (r^3)^2 by ring,sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)]

def potential (r : ℝ) := ∫ u in (0:ℝ)..r, 4*u^3

theorem primitive (r : ℝ) : potential r = r^4 := by
  rw [potential,intervalIntegral.integral_const_mul,integral_pow]
  norm_num
  ring

theorem flux (θ : ℝ) :
    HasDerivAt (fun a => potential (sin a)) (4*sin θ ^ 3 * cos θ) θ := by
  simp_rw [primitive]
  simpa using! (hasDerivAt_sin θ).pow 4

def action (N r v w : ℝ) := N * (-√(-(world r v w).det) + potential r * w)

def lagrangian (N r v w : ℝ) := N * (-(r^3)*√(lapseSq r v w) + r^4*w)

theorem reduced {r : ℝ} (hr : 0 ≤ r) (N v w : ℝ) :
    action N r v w = lagrangian N r v w := by
  rw [action,lagrangian,volume hr,primitive,neg_mul]

end
end Theory.Giant
