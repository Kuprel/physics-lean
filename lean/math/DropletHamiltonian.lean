import math.DropletSymplectic

/-!
# Area and energy of a Fourier mode

Squared radii are integrated at fixed area. The reduced Hamiltonian
is the harmonic trap moment in flux units. The sign-kernel form gives
rigid rotation at unit speed in the polar coordinate.
-/
namespace Theory.Droplet.Edge
noncomputable section
set_option autoImplicit false
open Real intervalIntegral

def profile (q : ℕ) (x y t : ℝ) := 1 + wave q x y t

def area (u : ℝ → ℝ) := (∫ t in (0:ℝ)..2*π, u t)/2

def energy (η : ℝ) (u : ℝ → ℝ) := (∫ t in (0:ℝ)..2*π, u t ^ 2)/(16*π*η^2)

def excess (N q : ℕ) (x y : ℝ) :=
  energy (planck N) (profile q x y) - energy (planck N) (fun _ => 1)

variable {N q : ℕ} {x y : ℝ}

theorem inside (q : ℕ) (h : |x| + |y| < 1/2) (t : ℝ) : 0 < profile q x y t := by
  have a := neg_le_abs (x*cos (q*t))
  have b := neg_le_abs (y*sin (q*t))
  rw [abs_mul] at a b
  unfold profile wave
  linarith [mul_le_of_le_one_right (abs_nonneg x) (abs_cos_le_one (q*t)),
    mul_le_of_le_one_right (abs_nonneg y) (abs_sin_le_one (q*t))]

theorem fixed_area (hq : 0 < q) (x y : ℝ) : area (profile q x y) = π := by
  unfold area profile
  rw [integral_add intervalIntegrable_const ((wave_cont q x y).intervalIntegrable _ _),
    wave_mean hq,intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem mode_square (hq : 0 < q) (x y : ℝ) :
    (∫ t in (0:ℝ)..2*π, profile q x y t ^ 2) = 2*π + 4*π*(x^2+y^2) := by
  have e (t : ℝ) : profile q x y t ^ 2 =
      1 + (2*wave q x y t + wave q x y t*wave q x y t) := by unfold profile; ring
  have c := wave_cont q x y
  have d : Continuous (fun t => 2*wave q x y t) := continuous_const.mul c
  have b : Continuous (fun t => wave q x y t*wave q x y t) := c.mul c
  rw [funext e,integral_add (g := fun t => 2*wave q x y t + wave q x y t*wave q x y t) intervalIntegrable_const
    (Continuous.intervalIntegrable (d.add b) _ _),integral_add (d.intervalIntegrable _ _)
    (b.intervalIntegrable _ _),integral_const_mul,wave_mean hq,orthogonal hq,ite_eq_left rfl,
    intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem hamiltonian (hn : 0 < N) (hq : 0 < q) (x y : ℝ) :
    excess N q x y = (N:ℝ)^2 * (x^2+y^2) := by
  rw [excess,energy,energy,mode_square hq,intervalIntegral.integral_const,smul_eq_mul,planck]
  have := Real.pi_pos
  field_simp
  ring

def velocity (N q : ℕ) (x y : ℝ) : ℝ × ℝ :=
  (planck N * poisson N q * deriv (excess N q x) y,
    -planck N * poisson N q * deriv (fun t => excess N q t y) x)

theorem equations (hn : 0 < N) (hq : 0 < q) (x y : ℝ) :
    velocity N q x y = ((q:ℝ)*y,-(q:ℝ)*x) := by
  have d (t : ℝ) : HasDerivAt (fun b => b^2) (2*t) t := by
    simpa using! (hasDerivAt_id' t).pow 2
  rw [velocity,funext (hamiltonian hn hq x)]
  simp_rw [hamiltonian hn hq,bracket hn hq]
  rw [((d y).const_add (x^2) |>.const_mul ((N:ℝ)^2)).deriv,
    ((d x).add_const (y^2) |>.const_mul ((N:ℝ)^2)).deriv,planck]
  congr 1 <;> field_simp

theorem transport (hn : 0 < N) (hq : 0 < q) (x y φ : ℝ) :
    HasDerivAt (fun t => profile q x y (φ+t))
      (wave q (velocity N q x y).1 (velocity N q x y).2 φ) 0 := by
  have a := ((hasDerivAt_id' (0:ℝ)).const_add φ).const_mul (q:ℝ)
  rw [equations hn hq]
  apply ((((a.cos).const_mul (2*x)).add ((a.sin).const_mul (2*y))).const_add 1).congr_deriv
  simp only [wave,add_zero]
  ring

end
end Theory.Droplet.Edge
