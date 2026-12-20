import math.BMNBetheAcceleration

/-!
# The rational phase as a polynomial endpoint condition
-/
namespace Theory.PlaneWave.FourLoop
noncomputable section
set_option autoImplicit false

open Real Bethe Filter Topology Set
variable {J n : ℕ} {g x : ℝ}

def slope (J : ℕ) (g x : ℝ) := excess J g x / (factor J*g)

def bulkRate (t p : ℝ) := p+t*p^2/4

def weight (t p : ℝ) := 1+t*p*(8-bulkRate t p)/16

def edgeSize (p k : ℝ) := p*k/4

theorem scaled (hJ : 0 < J) (hg : 0 < g) (x : ℝ) :
    factor J*g*slope J g x = excess J g x := by
  rw [slope,mul_div_cancel₀ _ (mul_pos (factor_pos hJ) hg).ne']

theorem dispersion (hJ : 0 < J) (hg : 0 < g) (x : ℝ) :
    bulkRate (factor J*g) (slope J g x) = eigen x := by
  have m : excess J g x + excess J g x^2/4 = factor J*g*eigen x := by
    unfold excess energy
    have e := freq_sq J hg.le x
    unfold band waveNumber at e
    unfold factor eigen
    simp only [mul_pow,div_pow] at e
    linear_combination e
  rw [← scaled hJ hg x] at m
  apply mul_left_cancel₀ (mul_pos (factor_pos hJ) hg).ne'
  rw [bulkRate]
  linear_combination m

theorem phase_relation (s : Solution J n g 0 x) (hg : 0 ≤ g) :
    let w := freq J g x
    sin (((J:ℝ)+1)*x)*denom x w =
      -cos (((J:ℝ)+1)*x)*(w-1)*sin x*cos x := by
  dsimp only
  have p := s.branch
  rw [Branch,zero_mul,add_zero] at p
  have e : ((J:ℝ)+1)*x = n*π+arctan (changeAngle x (freq J g x)) := by
    rw [← angle_identity s.in_range (freq_pos J hg x)]
    linear_combination p
  have q := (denom_pos s.cos_pos (freq_pos J hg x)).ne'
  rw [e,sin_add,cos_add,sin_nat_mul_pi,zero_mul,zero_mul,zero_add,sub_zero,sin_arctan,cos_arctan]
  rw [show changeAngle x (freq J g x) =
    -(freq J g x-1)*sin x*cos x / denom x (freq J g x) by
      unfold changeAngle base
      rw [← sinc_identity x]
      ring]
  field_simp

theorem endpoint (hJ : 0 < J) (hg : 0 < g) (s : Solution J n g 0 x) :
    let t := factor J*g
    let p := slope J g x
    weight t p * mismatch J x = t * edgeSize p (cos ((J:ℝ)*x)) * bulkRate t p := by
  dsimp only
  rw [weight,dispersion hJ hg,edgeSize,
    show (J:ℝ)*x = ((J:ℝ)+1)*x-x by ring,cos_sub,mismatch,eigen]
  have a := phase_relation s hg.le
  dsimp only [denom] at a
  have b := scaled hJ hg x
  unfold excess energy at b
  rw [show factor J*g * (slope J g x * (cos (((J:ℝ)+1)*x)*cos x +
      sin (((J:ℝ)+1)*x)*sin x)/4) = factor J*g*slope J g x *
      (cos (((J:ℝ)+1)*x)*cos x+sin (((J:ℝ)+1)*x)*sin x)/4 by ring,b]
  linear_combination -8*sin x*a +
    8*sin (((J:ℝ)+1)*x)*sin x*(freq J g x)*(sin_sq_add_cos_sq x)

end
end Theory.PlaneWave.FourLoop
