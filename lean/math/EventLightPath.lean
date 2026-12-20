import math.EventFreeRay

/-!
# The affine ray satisfies all four geodesic first-order equations

The radius from the integral provides radial velocity. Conservation
of energy and angular momentum then determines the advanced-time
and angular velocities.
-/
namespace Theory.EventGeometry.Orbital.Ray
noncomputable section
open Set Orbit

variable {m E L t : ℝ}

def radial (m E L t : ℝ) := speed m E L (radius m E L t)
def advanced (m E L t : ℝ) := (E + radial m E L t) / lapse m (radius m E L t)
def azimuth (m E L t : ℝ) := L / (radius m E L t)^2

theorem assembled {r v : ℝ → ℝ} (hr : 0 < r t) (a : 0 < lapse m (r t))
    (d : HasDerivAt r (v t) t) (e : HasDerivAt v (-Orbit.slope m 0 L (r t)/2) t)
    (p : (v t)^2 = E^2 - potential m 0 L (r t)) :
    Geodesic m 0 r (fun s => (E+v s)/lapse m (r s)) v (fun s => L/(r s)^2) t := by
  let x := r t
  let u := v t
  let f := lapse m x
  let w := (E+u)/f
  let y := L/x^2
  have hx : 0 < x := hr
  have hf : 0 < f := a
  have n : f*w^2 - 2*w*u - x^2*y^2 = 0 := by
    have k : u^2 = E^2 - f*(L^2/x^2) := by simpa [potential,f,u,x] using p
    unfold w y
    field_simp at k ⊢
    linarith only [k]
  have b : -Orbit.slope m 0 L x/2 =
      -m/x^2*(f*w^2-2*w*u) + f*x*y^2 := by
    rw [sub_eq_zero.mp n]
    unfold Orbit.slope y f lapse
    field_simp
    ring
  have l : HasDerivAt (fun s => lapse m (r s)) (2*m*u/x^2) t := by
    apply (((hasDerivAt_const t (2*m)).div d hr.ne').const_sub 1).congr_deriv
    simp [u,x,neg_div]
  refine ⟨hr,d,?_,e.congr_deriv b,?_,n⟩
  · apply ((e.const_add E).div l a.ne').congr_deriv
    change ((-Orbit.slope m 0 L x/2)*f - (E+u)*(2*m*u/x^2))/f^2 = -m/x^2*w^2 + x*y^2
    have k : E+u = w*f := (div_mul_cancel₀ _ hf.ne').symm
    rw [b,k]
    field_simp
    ring
  · apply ((hasDerivAt_const t L).div (d.pow 2) (by simpa using hr.ne')).congr_deriv
    simp only [Pi.pow_apply]
    field_simp
    ring

namespace Clear
variable (h : Clear m E L)
include h

theorem speed_rate (u : t ∈ window m E L) :
    HasDerivAt (radial m E L) (-Orbit.slope m 0 L (radius m E L t)/2) t := by
  have g : radius m E L t ∈ Ioi (2*m) := Function.invFunOn_mem u
  have p := h.speed_pos g
  apply ((h.slope g).comp t (h.dr u)).congr_deriv
  field_simp

theorem lapse_pos (u : t ∈ window m E L) : 0 < lapse m (radius m E L t) := by
  have g : radius m E L t ∈ Ioi (2*m) := Function.invFunOn_mem u
  exact sub_pos.mpr ((div_lt_one (h.positive g)).mpr g)

theorem solution (u : t ∈ window m E L) :
    Geodesic m 0 (radius m E L) (advanced m E L) (radial m E L) (azimuth m E L) t ∧
    0 < radial m E L t ∧
    Orbit.energy m (radius m E L t) (advanced m E L t) (radial m E L t) = E ∧
    angular (radius m E L t) (azimuth m E L t) = L := by
  have g : radius m E L t ∈ Ioi (2*m) := Function.invFunOn_mem u
  refine ⟨assembled (h.positive g) (h.lapse_pos u) (h.dr u) (h.speed_rate u) (h.speed_sq g),
    h.speed_pos g,?_,?_⟩
  · rw [Orbit.energy,advanced,mul_div_cancel₀ _ (h.lapse_pos u).ne',add_sub_cancel_right]
  · rw [angular,azimuth,mul_div_cancel₀ _ (sq_pos_of_pos (h.positive g)).ne']

end Clear
end
end Theory.EventGeometry.Orbital.Ray
