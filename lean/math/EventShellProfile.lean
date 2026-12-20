import math.EventShellShape
import math.EventSphericalProfile

/-!
# Static time coefficient for the shell

Place the inner zero at any chosen R between 1.95 and 2. The
function Z is the derivative of r f(r), with V its derivative.
Squared areal radius is used for the exterior profile.
-/
namespace Theory.EventGeometry.Spherical.Radial.Shell
noncomputable section
open Real Set Layer

def gain (R : ℝ) := (2-R)/(3/32*(21/8-R))
def f (R r : ℝ) := (r-2+gain R*shape r)/r
def Z (R r : ℝ) := 1+gain R*first r
def V (R r : ℝ) := gain R*second r
def a (R r : ℝ) := (Z R r-f R r)/(2*r^2)
def j (R r : ℝ) := (r*V R r-3*(Z R r-f R r))/(4*r^4)

variable {R r x : ℝ}

theorem gain_range (h : Allowed R) : 0 ≤ gain R ∧ gain R ≤ 4/5 := by
  have b : 0 < 3/32*(21/8-R) := by linarith only [h.upper]
  refine ⟨div_nonneg (sub_nonneg.mpr h.upper) b.le,?_⟩
  rw [gain,div_le_iff₀ b]
  linarith only [h.lower]

theorem join (h : Allowed R) : gain R*shape R = 2-R := by
  rw [(below (show R ≤ 5/2 by linarith only [h.upper])).1,gain]
  exact div_mul_cancel₀ _ (by linarith only [h.upper])

theorem limits (h : Allowed R) (p : R ≤ r) :
    1-2/r ≤ f R r ∧ f R r ≤ 1-R/r := by
  have v := h.positive.trans_le p
  have k := (gain_range h).1
  have z := mul_le_mul_of_nonneg_left (decreasing p) k
  rw [join h] at z
  unfold f
  field_simp
  constructor <;> linarith only [mul_nonneg k (nonnegative r),z]

theorem Z_bounds (h : Allowed R) (r : ℝ) : 37/40 ≤ Z R r ∧ Z R r ≤ 1 := by
  obtain ⟨p,q⟩ := gain_range h
  obtain ⟨m,n⟩ := first_range r
  unfold Z
  constructor <;> linarith only [mul_nonpos_of_nonneg_of_nonpos p n,q,
    mul_le_mul_of_nonneg_left m p]

theorem positive (h : Allowed R) (r : ℝ) : 0 < Z R r :=
  lt_of_lt_of_le (by norm_num) (Z_bounds h r).1

theorem V_bounds (h : Allowed R) (r : ℝ) : 0 ≤ V R r ∧ V R r ≤ 3/5 := by
  obtain ⟨p,q⟩ := gain_range h
  obtain ⟨m,n⟩ := second_range r
  exact ⟨mul_nonneg p m,(mul_le_mul q n m (by norm_num)).trans (by norm_num)⟩

theorem outer_values (R : ℝ) (h : 11/4 ≤ r) :
    f R r = 1-2/r ∧ Z R r = 1 ∧ V R r = 0 := by
  have b : 0 < r := by linarith
  obtain ⟨p,q,w⟩ := above h
  simp only [f,Z,V,p,q,w,mul_zero,add_zero,and_true]
  field_simp

theorem signs (h : Allowed R) (p : R ≤ r) :
    0 < Z R r-f R r ∧ r*V R r < 3*(Z R r-f R r) := by
  have y := h.positive.trans_le p
  rcases le_total (11/4) r with e|e
  · obtain ⟨u,w,k⟩ := outer_values R e
    rw [u,w,k]
    constructor <;> linarith only [div_pos (by norm_num : (0:ℝ) < 2) y]
  have m : 7/10 < R/r := by
    rw [lt_div_iff₀ y]
    linarith only [h.lower,e]
  have v := mul_le_mul e (V_bounds h r).2 (V_bounds h r).1 (by norm_num)
  constructor <;> linarith only [m,(limits h p).2,(Z_bounds h r).1,v]

theorem dZ (R r : ℝ) : HasDerivAt (Z R) (V R r) r :=
  ((deriv_first r).const_mul (gain R)).const_add 1

theorem df (R : ℝ) (p : 0 < r) : HasDerivAt (f R) ((Z R r-f R r)/r) r := by
  apply ((((hasDerivAt_id' r).sub_const 2).add ((deriv_shape r).const_mul (gain R))).div
    (hasDerivAt_id' r) p.ne').congr_deriv
  simp only [Z,f,Pi.add_apply]
  field_simp

theorem da (R : ℝ) (p : 0 < r) : HasDerivAt (a R) (j R r*(2*r)) r := by
  apply (((dZ R r).sub (df R p)).div (((hasDerivAt_id' r).pow 2).const_mul 2)
    (show 2*r^2 ≠ 0 by positivity)).congr_deriv
  simp only [j,Pi.sub_apply,Pi.pow_apply]
  field_simp
  ring

theorem radial_input (h : Allowed R) (u : R^2 ≤ x) : R ≤ √x := (le_sqrt h.positive.le
  ((sq_nonneg _).trans u)).mpr u

def profile (R : ℝ) (h : Allowed R) : Exterior where
  h := R^2
  p := 9
  F x := f R (√x)
  A x := a R (√x)
  J x := j R (√x)
  hh := sq_pos_of_pos h.positive
  hp := by linarith only [h.roof]
  horizon := by rw [sqrt_sq h.positive.le,f,join h]; ring
  photon := by
    obtain ⟨u,v,_⟩ := outer_values (r:=3) R (by norm_num)
    norm_num [a,u,v]
  first x u := by
    have k := h.positive.trans_le (radial_input h u)
    apply ((df R k).comp (h:=Real.sqrt) x (hasDerivAt_sqrt (sqrt_pos.mp k).ne')).congr_deriv
    rw [a]
    field_simp
  second x u := by
    have k := h.positive.trans_le (radial_input h u)
    apply ((da R k).comp (h:=Real.sqrt) x (hasDerivAt_sqrt (sqrt_pos.mp k).ne')).congr_deriv
    field_simp
  rising x u := div_pos (signs h (radial_input h u)).1
    (mul_pos (by norm_num) (sq_pos_of_pos (h.positive.trans_le (radial_input h u))))
  falling x u := div_neg_of_neg_of_pos (sub_neg.mpr (signs h (radial_input h u)).2)
    (mul_pos (by norm_num) (pow_pos (h.positive.trans_le (radial_input h u)) _))
  bounded x u := (limits h (radial_input h u)).2.trans
    (sub_le_self _ (div_nonneg h.positive.le (sqrt_nonneg _)))

end
end Theory.EventGeometry.Spherical.Radial.Shell
