import math.EventOrbitSpectrum

/-!
# Parallel transport rate from the orbit's connection

The comoving radial and tangential axes are not parallel along the
circle. Compute their rotation from the smooth connection used in
the curvature calculation.
-/
namespace Theory.EventGeometry.Orbital.Circle
noncomputable section
open Matrix Real Schwarzschild Curvature

variable (C : Circle)

def angularRate := C.lapse*C.w/(C.r*C.gamma)

theorem angularRate_pos : 0 < C.angularRate :=
  div_pos (mul_pos C.lapse_pos C.w_pos) (mul_pos C.hr C.gamma_pos)

theorem angularRate_sq : C.angularRate^2 = C.a := by
  have r := C.hr
  have g := C.gamma_pos
  have h := C.velocity
  rw [u] at h
  rw [angularRate,div_pow,mul_pow,mul_pow,lapse_sq,← h,a]
  field_simp

theorem boost_rate : C.m*C.gamma/(C.r^2*C.lapse) = C.angularRate*C.w := by
  have r := C.hr
  have g := C.gamma_pos
  have l := C.lapse_pos
  have h := C.velocity
  rw [u,← C.lapse_sq] at h
  rw [angularRate]
  field_simp at h ⊢
  linarith

theorem turn_rate : C.lapse*C.w/C.r = C.angularRate*C.gamma := by
  have r := C.hr
  have g := C.gamma_pos
  rw [angularRate]
  field_simp

def localFrame (p : V) := C.staticFrame (C.rider.boost p)
def velocityVector := C.localFrame ![1,0,0,0]

theorem velocity_eq : C.velocityVector = ![C.rate,0,0,C.omega] := by
  simp [velocityVector,localFrame,rider,Observer.boost,staticFrame,rate,omega]

def along (t : ℝ) (p : V) : V := fun a =>
  ∑ i, C.velocityVector i * ∑ j, C.value t (C.connectionField i a j) * p j

theorem position_cosine (t : ℝ) : C.value t Schwarzschild.cosine = 0 := by
  rw [Schwarzschild.cosine,map_neg,map_mul,position_sine,one_mul,neg_eq_zero]
  change (1/2 : ℝ) * (Real.exp (1*C.position t 2) - Real.exp (-1*C.position t 2)) = 0
  simp [position]

theorem along_eq (t : ℝ) (p : V) : C.along t p =
    ![C.rate*(C.m*(C.r⁻¹)^2*(C.lapse^2)⁻¹*p 1),
      C.rate*(C.m*(C.r⁻¹)^2*C.lapse^2*p 0) - C.omega*(C.r*C.lapse^2*p 3),
      0,C.omega*(C.r⁻¹*p 1)] := by
  have h : C.connectionField = connection (constFn C.m) (Schwarzschild.radius C.m)
      (reciprocal C.m C.hm.le) (lapseInv C.m) sine Schwarzschild.cosine coshFn :=
    Schwarzschild.levi_civita _ _ _ _ _ _ _ _ (smooth_chart C.m C.hm.le)
      (lapse_mul_lapseInv C.m C.hm.le)
  have a : C.value t (constFn C.m) = C.m := rfl
  funext i
  fin_cases i <;> simp [along,C.velocity_eq,h,connection,Fin.sum_univ_four,a,C.position_radius,
    C.position_sine,C.position_cosine,C.position_f,C.position_fi,C.position_inv]
  ring

theorem along_static (t : ℝ) (p : V) : C.along t (C.staticFrame p) =
    C.staticFrame ![(C.angularRate*C.w)*p 1,
      C.angularRate*C.w*p 0-C.angularRate*C.gamma*p 3,0,C.angularRate*C.gamma*p 1] := by
  have hr := C.hr
  have hn := C.lapse_pos
  rw [along_eq,← C.boost_rate,← C.turn_rate]
  funext i
  fin_cases i <;> simp [staticFrame,rate,omega] <;> field_simp

theorem along_local (t : ℝ) (p : V) : C.along t (C.localFrame p) =
    C.localFrame ![0,-C.angularRate*p 3,0,C.angularRate*p 1] := by
  rw [localFrame,localFrame,along_static]
  congr 1
  funext i
  fin_cases i <;> simp [rider,Observer.boost]
  · ring
  · linear_combination -C.angularRate * p 3 * C.gamma_sq
  · ring

theorem parallel_velocity (t : ℝ) : C.along t C.velocityVector = 0 := by
  rw [velocityVector,along_local]
  funext i
  fin_cases i <;> simp [localFrame,staticFrame,Observer.boost]

end
end Theory.EventGeometry.Orbital.Circle
