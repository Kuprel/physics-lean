import math.EventBarrier
import math.Schwarzschild

/-!
# Frame of an observer and locally normalized photons

The radial and vertical axes stay fixed under a tangential Lorentz
boost. A sky direction is the propagation direction of an arriving
photon. Pointing back to its source reverses all three axes and
preserves angular radii.
-/
namespace Theory.EventGeometry.Orbital
noncomputable section

structure Observer where
  g : ℝ
  w : ℝ
  pos : 0 < g
  norm : g^2 = 1 + w^2

def hover : Observer := ⟨1,0,one_pos,by norm_num⟩
def Circle.rider (C : Circle) : Observer := ⟨C.gamma,C.w,C.gamma_pos,C.gamma_sq⟩

structure Sky where
  x : ℝ
  y : ℝ
  h : ℝ
  unit : x^2 + y^2 + h^2 = 1

abbrev V := Fin 4 → ℝ
def eta (p q : V) := -p 0*q 0 + p 1*q 1 + p 2*q 2 + p 3*q 3

namespace Observer
variable (O : Observer) (d : Sky)

/-- Order of the components is time, radial, vertical, tangential. -/
def boost (p : V) : V :=
  ![O.g * p 0 + O.w * p 3,p 1,p 2,O.w * p 0 + O.g * p 3]

theorem isometry (p q : V) : eta (O.boost p) (O.boost q) = eta p q := by
  simp [eta,boost]
  linear_combination (p 3*q 3-p 0*q 0) * O.norm

def T := O.g + O.w*d.y
def Y := O.w + O.g*d.y

theorem future : 0 < O.T d := by
  have h : d.y^2 ≤ 1 := by nlinarith [d.unit,sq_nonneg d.x,sq_nonneg d.h]
  have b := mul_le_mul_of_nonneg_left h (sq_nonneg O.w)
  have a : (O.w*d.y)^2 < O.g^2 := by rw [mul_pow,O.norm]; linarith
  unfold T
  nlinarith [O.pos]

theorem null : d.x^2 + d.h^2 + (O.Y d)^2 = (O.T d)^2 := by
  unfold Y T
  linear_combination d.unit + (d.y^2 - 1) * O.norm

def ray : V := ![O.T d,d.x,d.h,O.Y d]

theorem ray_eq : O.ray d = O.boost ![1,d.x,d.h,d.y] := by simp [ray,boost,T,Y]

theorem lightlike : eta (O.ray d) (O.ray d) = 0 := by
  rw [ray_eq,isometry]
  simp [eta]
  linear_combination d.unit

theorem energy_one : eta (O.boost ![1,0,0,0]) (O.ray d) = -1 := by
  rw [ray_eq,isometry]
  simp [eta]

end Observer

namespace Circle
variable (C : Circle)

def ingoing (p : V) : V :=
  ![(p 0+p 1)/C.lapse,C.lapse*p 1,p 2/C.r,p 3/C.r]

theorem lapse_eq : Schwarzschild.lapse C.m C.r⁻¹ = C.lapse^2 := by
  rw [lapse_sq,f,Orbit.lapse,Schwarzschild.lapse,div_eq_mul_inv]

theorem ingoing_isometry (p q : V) :
    Schwarzschild.form C.m C.r 1 (C.ingoing p) (C.ingoing q) = eta p q := by
  have a := C.lapse_pos
  have b := C.hr
  rw [Schwarzschild.form_eq,lapse_eq]
  simp [ingoing,eta]
  field_simp
  ring

theorem energy (p : V) :
    Orbit.energy C.m C.r (C.ingoing p 0) (C.ingoing p 1) = C.lapse*p 0 := by
  have a := C.lapse_pos
  rw [Orbit.energy,show Orbit.lapse C.m C.r = C.lapse^2 from C.lapse_sq.symm]
  simp [ingoing]
  field_simp
  ring

theorem angular (p : V) :
    (Orbit.angular C.r (C.ingoing p 2))^2 + (Orbit.angular C.r (C.ingoing p 3))^2 =
      C.r^2*(p 2^2+p 3^2) := by
  have a := C.hr
  simp [Orbit.angular,ingoing]
  field_simp

theorem rides : C.ingoing (C.rider.boost ![1,0,0,0]) = ![C.rate,0,0,C.omega] := by
  simp [ingoing,rider,Observer.boost,rate,omega]

end Circle
end
end Theory.EventGeometry.Orbital
