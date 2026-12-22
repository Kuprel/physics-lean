import math.AdSFocusing

/-!
# Energy along moving spheres

In central proper time the two characteristic speeds are ±A exp(−δ).
Along either null direction the change in enclosed mass is an exact
signed square. The proof uses the local law derived from the radial
constraint, with no additional field equation.
-/
namespace Theory.AdSConcentration
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSDynamics Real Set

variable {s : Evolution} {T t x v : ℝ} {r : ℝ → ℝ}

theorem moving {f : Field} (d : Smooth f) (a : HasDerivAt r v t) :
    HasDerivAt (fun u => f (u,r u)) (dt f (t,r t) + v*dx f (t,r t)) t := by
  have w := (d.differentiable (by simp) (t,r t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk a)
  apply w.congr_deriv
  rw [dx_eq d,dt_eq d,show ((1,v) : ℝ × ℝ) = (1,0) + v • ((0,1) : ℝ × ℝ) by ext <;> simp,
    map_add,map_smul,smul_eq_mul]

def light (s : Evolution) (t x : ℝ) :=
  tan x ^ 3 * s.A (t,x) * s.speed (t,x)

theorem outward (s : Evolution) (t x : ℝ) :
    current s t x + s.speed (t,x)*density s t x =
      light s t x * (s.velocity (t,x) + radial s.phi t x)^2 := by
  simp only [current,Evolution.flux,density,energy,dx,light]
  ring

theorem inward (s : Evolution) (t x : ℝ) :
    current s t x - s.speed (t,x)*density s t x =
      -(light s t x * (s.velocity (t,x) - radial s.phi t x)^2) := by
  simp only [current,Evolution.flux,density,energy,dx,light]
  ring

variable (h : s.solves T)
include h

theorem light_pos (u : t ∈ Icc (0:ℝ) T) (p : x ∈ interiorRadius) : 0 < light s t x :=
  mul_pos (mul_pos (pow_pos (coeff p).2.2 _) (pos h u (Ioo_subset_Icc_self p)))
    (speed_pos h u (Ioo_subset_Icc_self p))

theorem dominant (u : t ∈ Icc (0:ℝ) T) (p : x ∈ interiorRadius) :
    |current s t x| ≤ s.speed (t,x)*density s t x := by
  have a := outward s t x
  have b := inward s t x
  have c := light_pos h u p
  have p := mul_nonneg c.le (sq_nonneg (s.velocity (t,x)+radial s.phi t x))
  have q := mul_nonneg c.le (sq_nonneg (s.velocity (t,x)-radial s.phi t x))
  exact abs_le.mpr ⟨by linarith only [a,p],by linarith only [b,q]⟩

theorem moving_mass (u : t ∈ Ioo (0:ℝ) T) (p : r t ∈ interiorRadius)
    (a : HasDerivAt r v t) :
    HasDerivAt (fun z => mass s z (r z)) (current s t (r t)+v*density s t (r t)) t := by
  have m := ((factor_deriv p).comp t a).mul ((moving (smooth_A s) a).const_sub 1)
  apply m.congr_deriv
  rw [← rate_eq h u p,← radial_balance h (Ioo_subset_Icc_self u) p]
  simp only [Function.comp_apply,dt,dx,rate]
  ring

theorem null_out (u : t ∈ Ioo (0:ℝ) T) (p : r t ∈ interiorRadius)
    (a : HasDerivAt r (s.speed (t,r t)) t) :
    HasDerivAt (fun z => mass s z (r z))
      (light s t (r t) * (s.velocity (t,r t)+radial s.phi t (r t))^2) t := by
  rw [← outward]
  exact moving_mass h u p a

theorem null_in (u : t ∈ Ioo (0:ℝ) T) (p : r t ∈ interiorRadius)
    (a : HasDerivAt r (-s.speed (t,r t)) t) :
    HasDerivAt (fun z => mass s z (r z))
      (-(light s t (r t) * (s.velocity (t,r t)-radial s.phi t (r t))^2)) t := by
  rw [← inward,sub_eq_add_neg,← neg_mul]
  exact moving_mass h u p a

end
end Theory.AdSConcentration
