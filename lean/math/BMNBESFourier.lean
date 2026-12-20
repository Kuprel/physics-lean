import math.BMNBESTorus
import math.BMNBESGamma

/-!
# The real and imaginary parts of the DHM Fourier coefficients
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Function

def oscillation (r s : ℕ) (t : ℝ × ℝ) := r*t.1 + s*t.2
def chord (h : ℝ) (t : ℝ × ℝ) := 2*h*(cos t.1 - cos t.2)

/-- Real part of c_{r,s} in eq. (4.3) of Vieira and Volin, arXiv:1012.3992.
Here h is the square root of λ/(16π²). -/
def density (h : ℝ) (r s : ℕ) (t : ℝ × ℝ) :=
  cos (oscillation r s t)*argument (chord h t)

def fourier (h : ℝ) (r s : ℕ) := square (2*π) (density h r s)

def imaginary (h : ℝ) (r s : ℕ) (t : ℝ × ℝ) :=
  sin (oscillation r s t)*argument (chord h t)

theorem density_cont (h : ℝ) (r s : ℕ) : Continuous (density h r s) := by
  unfold density oscillation chord
  apply Continuous.mul (by fun_prop)
  exact argument_cont.comp (by fun_prop)

theorem fourier_swap (h : ℝ) (r s : ℕ) : fourier h s r = -fourier h r s := by
  rw [fourier,square_swap (by positivity) (density_cont _ _ _)]
  have a (t : ℝ × ℝ) : density h s r (t.2,t.1) = -1*density h r s t := by
    simp only [density,oscillation,chord,add_comm (s*t.2) (r*t.1),
      show 2*h*(cos t.2-cos t.1) = -(2*h*(cos t.1-cos t.2)) by ring,argument_neg]
    ring
  simp only [a,square_mul,fourier]
  rw [neg_one_mul]

theorem imaginary_zero (h : ℝ) (r s : ℕ) : square (2*π) (imaginary h r s) = 0 := by
  apply mean_odd
  intro x
  rw [← mean_reflect (fun y => imaginary h r s (2*π-x,y)) (2*π)]
  have a (y : ℝ) : imaginary h r s (2*π-x,2*π-y) = -1*imaginary h r s (x,y) := by
    simp only [imaginary,oscillation,chord,cos_two_pi_sub]
    rw [show (r:ℝ)*(2*π-x)+s*(2*π-y) = -(r*x+s*y)+(↑(r+s):ℝ)*(2*π)
        by push_cast; ring,sin_add_nat_mul_two_pi,sin_neg]
    ring
  simp only [a,mean_mul]
  rw [neg_one_mul]

theorem density_left (h : ℝ) (r s : ℕ) (x y : ℝ) : density h r s (x+2*π,y) = density h r s (x,y) := by
  simp only [density,oscillation,chord,cos_add_two_pi]
  rw [show (r:ℝ)*(x+2*π)+s*y = r*x+s*y+r*(2*π) by ring,cos_add_nat_mul_two_pi]

theorem density_right (h : ℝ) (r s : ℕ) (x : ℝ) : Periodic (fun y => density h r s (x,y)) (2*π) := by
  intro y
  simp only [density,oscillation,chord,cos_add_two_pi]
  rw [show (r:ℝ)*x+s*(y+2*π) = r*x+s*y+s*(2*π) by ring,cos_add_nat_mul_two_pi]

theorem density_rotate (h : ℝ) (r s : ℕ) :
    fourier h r s = square (2*π)
      (fun t => density h r s (t.1+t.2,t.1-t.2)) := by
  exact square_rotate (by positivity) (density_cont h r s)
    (density_left h r s) (density_right h r s)

theorem fourier_even {r s : ℕ} (k : ℕ) (hk : r+s = 2*k) (h : ℝ) :
    fourier h r s = 0 := by
  have piShift (x y : ℝ) : density h r s (π+x,π+y) = -1*density h r s (x,y) := by
    have a : (r:ℝ)*(π+x)+s*(π+y) = r*x+s*y+(k:ℝ)*(2*π) := by
      have e : (r:ℝ)+s = 2*k := by exact_mod_cast hk
      linear_combination π*e
    simp only [density,oscillation,chord,a,cos_add_nat_mul_two_pi]
    simp only [add_comm π x,add_comm π y,cos_add_pi]
    rw [show 2*h*(-cos x - -cos y) = -(2*h*(cos x-cos y)) by ring,argument_neg]
    ring
  have t := mean_shift (b := 2*π) (f := fun x => mean (2*π) fun y => density h r s (x,y))
    (by intro x; simp only [density_left]) π
  have u (x : ℝ) : mean (2*π) (fun y => density h r s (π+x,y)) =
      -1*mean (2*π) (fun y => density h r s (x,y)) := by
    rw [← mean_shift (density_right h r s (π+x)) π]
    simp only [piShift,mean_mul]
  simp only [u,mean_mul] at t
  unfold fourier square
  linarith

end
end Theory.PlaneWave.BES
