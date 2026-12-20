import math.EventInnerMass
import math.EventSphericalSize

/-!
# An invisible layer with nonnegative density

The static spherical profile and both derivatives agree with the
unit-mass vacuum profile from squared radius nine onwards. The two
weak energy inequalities hold all the way to the inner zero. The
dominant energy condition fails for every nontrivial member.
-/
namespace Theory.EventGeometry.Spherical.Layer
noncomputable section
open Real Set

def lapse (r x : ℝ) := 1-2/√x + gain r * depth x^3
def slope (r x : ℝ) := 1/(x*√x) - 3*gain r*depth x^2
def bend (r x : ℝ) := -3/(2*x^2*√x) + 6*gain r*depth x

theorem deriv_lapse (r x : ℝ) (h : 0 < x) :
    HasDerivAt (lapse r) (slope r x) x := by
  have e := sqrt_pos.mpr h
  have a := (((hasDerivAt_const x (2:ℝ)).div ((hasDerivAt_id' x).sqrt h.ne') e.ne').const_sub 1)
  apply (a.add ((depth_pow x 3 (by decide)).const_mul (gain r))).congr_deriv
  norm_num [slope]
  field_simp
  nlinarith [sq_sqrt h.le]

theorem deriv_slope (r x : ℝ) (h : 0 < x) :
    HasDerivAt (slope r) (bend r x) x := by
  have e := sqrt_pos.mpr h
  have a := (hasDerivAt_const x (1:ℝ)).div ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).sqrt h.ne'))
      (mul_pos h e).ne'
  apply (a.sub ((depth_pow x 2 (by decide)).const_mul (3*gain r))).congr_deriv
  norm_num [bend]
  field_simp
  nlinarith [sq_sqrt h.le]

variable {r : ℝ}

theorem Allowed.bound (a : Allowed r) {x : ℝ} (h : r^2 ≤ x) : lapse r x ≤ 1 := by
  have u := (a.floor.trans_le h)
  have p : 0 < √x := sqrt_pos.mpr (by linarith)
  unfold lapse
  rcases le_total 9 x with v|v
  · rw [outer v]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero]
    exact sub_le_self _ (by positivity)
  have y : √x ≤ 3 := sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have b : 2/3 ≤ 2/√x := by rw [le_div_iff₀ p]; linarith
  have m := mul_le_mul_of_nonneg_right (a.budget h).1 (depth_nonneg x)
  have w : depth x ≤ 6 := by rw [inner v]; linarith
  linarith only [w,m,b]

def profile (r : ℝ) (a : Allowed r) : Exterior where
  h := r^2
  p := 9
  F := lapse r
  A := slope r
  J := bend r
  hh := sq_pos_of_pos a.positive
  hp := by linarith [a.roof]
  horizon := a.at_zero
  photon := by norm_num [lapse,slope,depth]
  first x b := deriv_lapse r x ((sq_pos_of_pos a.positive).trans_le b)
  second x b := deriv_slope r x ((sq_pos_of_pos a.positive).trans_le b)
  rising _ b := (a.signs b).1
  falling _ b := (a.signs b).2
  bounded _ b := a.bound b

theorem coefficients (a : Allowed r) {x : ℝ} (p : 0 < x) :
    (profile r a).D x = gain r*depth x^2*(6*x-depth x) ∧
    (profile r a).T x = gain r*x*depth x*(12*x-9*depth x) := by
  have u := sqrt_pos.mpr p
  simp only [Exterior.D,Exterior.T,densityTerm,pressureTerm,profile,lapse,slope,bend]
  constructor <;> field_simp <;> ring

theorem weak (a : Allowed r) : (profile r a).Weak := by
  have w (x : ℝ) (k : r^2 ≤ x) : 0 < x ∧ depth x ≤ 2*x := by
    have u := a.floor.trans_le k
    exact ⟨by linarith,max_le (by linarith) (by linarith)⟩
  have g := a.gain_nonneg
  constructor
  · intro x k
    obtain ⟨p,b⟩ := w x k
    rw [(coefficients a p).1]
    exact mul_nonneg (by positivity) (by linarith)
  intro x k
  obtain ⟨p,b⟩ := w x k
  have z := depth_nonneg x
  have y : 0 ≤ 12*x^2-3*x*depth x-depth x^2 := by
    nlinarith only [pow_le_pow_left₀ z b 2,mul_le_mul_of_nonneg_left b p.le,sq_nonneg x]
  rw [(coefficients a p).1,(coefficients a p).2]
  linarith only [mul_nonneg (mul_nonneg g z) y]

theorem not_dominant (a : Allowed r) (h : r < 2) : ¬ (profile r a).Dominant := by
  have u : 0 < 2/r-1 := sub_pos.mpr ((lt_div_iff₀ a.positive).mpr (by linarith))
  have g : 0 < gain r := div_pos u (pow_pos (by linarith [a.roof]) _)
  intro d
  have k := d.2 8 (show r^2 ≤ 8 by linarith [a.roof])
  obtain ⟨m,n⟩ := coefficients a (show (0:ℝ) < 8 by norm_num)
  rw [m,n,inner (by norm_num : (8:ℝ) ≤ 9)] at k
  linarith

end
end Theory.EventGeometry.Spherical.Layer
