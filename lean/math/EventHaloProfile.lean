import math.EventClockOptics

/-!
# A non-vacuum example with a changing radial factor

Take F = (r−5)/(r+4) and d = 1+1/r². The photon radius is 8.
Both coefficients vary on every open interval of observed radii.
-/
namespace Theory.EventGeometry.Spherical.Radial.Halo
noncomputable section
open Real Set

def f (r : ℝ) := (r-5)/(r+4)
def a (r : ℝ) := 9/(2*r*(r+4)^2)
def j (r : ℝ) := -(9*(3*r+4))/(4*r^3*(r+4)^3)
def e (r : ℝ) := 1/r^2
def d (r : ℝ) := 1+e r

variable {r : ℝ}

theorem df (p : 0 < r) : HasDerivAt f (2*r*a r) r := by
  apply (((hasDerivAt_id' r).sub_const 5).div ((hasDerivAt_id' r).add_const 4)
    (show r+4 ≠ 0 by positivity)).congr_deriv
  rw [a]
  field_simp
  all_goals ring

theorem da (p : 0 < r) : HasDerivAt a (2*r*j r) r := by
  have v := ((hasDerivAt_id' r).const_mul 2).mul (((hasDerivAt_id' r).add_const 4).pow 2)
  apply ((hasDerivAt_const r (9:ℝ)).div v (show 2*r*(r+4)^2 ≠ 0 by positivity)).congr_deriv
  simp only [j,Pi.mul_apply,Pi.pow_apply]
  field_simp
  ring

theorem dd (p : 0 < r) : HasDerivAt d (2*(-e r/r)) r := by
  apply ((((hasDerivAt_const r (1:ℝ)).div ((hasDerivAt_id' r).pow 2)
    (sq_pos_of_pos p).ne').const_add 1)).congr_deriv
  simp only [e,Pi.pow_apply]
  field_simp
  all_goals ring

def model : Exterior where
  h := 25
  p := 64
  F x := f (√x)
  A x := a (√x)
  J x := j (√x)
  hh := by norm_num
  hp := by norm_num
  horizon := by norm_num [f]
  photon := by norm_num [f,a]
  first x u := by
    have k : 0 < x := by linarith only [u]
    have b := sqrt_pos.mpr k
    apply ((df b).comp (h:=Real.sqrt) x (hasDerivAt_sqrt k.ne')).congr_deriv
    field_simp
  second x u := by
    have k : 0 < x := by linarith only [u]
    have b := sqrt_pos.mpr k
    apply ((da b).comp (h:=Real.sqrt) x (hasDerivAt_sqrt k.ne')).congr_deriv
    field_simp
  rising x u := by
    have k : 0 < x := by linarith only [u]
    unfold a; positivity
  falling x u := by
    have k : 0 < x := by linarith only [u]
    unfold j
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
  bounded x _ := by
    rw [f,div_le_iff₀ (by positivity)]
    linarith

theorem positive (p : 0 < r) : 0 < d r := by unfold d e; positivity

def factor : Factor model where
  D := d
  E r := -e r/r
  pos _ p := positive (Optics.radial_pos p)
  deriv _ p := dd (Optics.radial_pos p)

def b (r : ℝ) := 36/(r+4)^2
def c (r : ℝ) := 36*r/(r+4)^3

theorem entries (p : 0 < r) :
    factor.pressure r = e r - d r * b r ∧
    factor.density r = -factor.pressure r + 2*e r*f r ∧
    factor.transverse r = d r * c r - e r * (f r + r^2*a r) := by
  simp only [Factor.density,Factor.transverse,Factor.pressure,factor,model,
    sqrt_sq p.le,d,e,b,c,a,j,f]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

end
end Theory.EventGeometry.Spherical.Radial.Halo
