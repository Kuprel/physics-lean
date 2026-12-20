import math.EventSkyFrame
import math.EinsteinFromNull

/-!
# Curvature of the smooth exterior along a circular geodesic

This specializes the calculated Levi-Civita curvature, including all
normalization factors in the passage to an orthonormal frame.
-/
namespace Theory.EventGeometry.Orbital.Circle
noncomputable section
open Schwarzschild Curvature EinsteinGeometry Matrix

variable (C : Circle)

def position (t : ℝ) : V :=
  ![C.rate*t,Real.log (C.r-2*C.m),0,C.omega*t]

def gField := Schwarzschild.metric (constFn C.m) (Schwarzschild.radius C.m)
    (reciprocal C.m C.hm.le) (lapseInv C.m) sine

def giField := Schwarzschild.inverse (constFn C.m) (reciprocal C.m C.hm.le)
    (lapseInv C.m) coshFn

def connectionField := Curvature.leviCivita frame C.gField C.giField

def value (t : ℝ) := point (C.position t)

theorem position_radius (t : ℝ) :
    C.value t (Schwarzschild.radius C.m) = C.r := by
  have p : 0 < C.r-2*C.m := by linarith [C.hm,C.outside]
  change 2*C.m + Real.exp (1*C.position t 1) = C.r
  simp [position,Real.exp_log p]

theorem position_inv (t : ℝ) :
    C.value t (reciprocal C.m C.hm.le) = C.r⁻¹ := by
  have e := congrArg (C.value t) (radius_mul_reciprocal C.m C.hm.le)
  rw [map_mul,map_one,position_radius] at e
  exact (inv_eq_of_mul_eq_one_right e).symm

theorem position_sine (t : ℝ) : C.value t sine = 1 := by
  change (Real.cosh (C.position t 2))⁻¹ = 1
  simp [position]

theorem position_f (t : ℝ) :
    C.value t (Schwarzschild.lapse (constFn C.m) (reciprocal C.m C.hm.le)) = C.lapse^2 := by
  rw [Schwarzschild.lapse,map_sub,map_one,map_mul,map_mul,map_ofNat,position_inv,
    show C.value t (constFn C.m) = C.m from rfl]
  exact C.lapse_eq

theorem position_fi (t : ℝ) :
    C.value t (lapseInv C.m) = (C.lapse^2)⁻¹ := by
  have e := congrArg (C.value t) (lapse_mul_lapseInv C.m C.hm.le)
  rw [map_mul,map_one,position_f] at e
  exact (inv_eq_of_mul_eq_one_right e).symm

def g := Schwarzschild.metric C.m C.r C.r⁻¹ (C.lapse^2)⁻¹ 1

theorem g_eq (t : ℝ) (i j : Fin 4) : C.value t (C.gField i j) = C.g i j := by
  fin_cases i <;> fin_cases j <;>
    simp [gField,g,Schwarzschild.metric,C.position_f,C.position_fi,C.position_radius,
      C.position_sine,C.lapse_eq]

theorem sectional_eq (t : ℝ) (i j : Fin 4) :
    C.value t (sectional (constFn C.m) (reciprocal C.m C.hm.le) i j) =
      sectional C.m C.r⁻¹ i j := by
  have e : C.value t (constFn C.m) = C.m := rfl
  fin_cases i <;> fin_cases j <;> simp [sectional,C.position_inv,e,map_ofNat]

def rm (t : ℝ) (c d a b : Fin 4) :=
  C.value t (curvature frame C.connectionField c d a b)

theorem rm_eq (t : ℝ) (c d a b : Fin 4) :
    C.rm t c d a b = sectional C.m C.r⁻¹ c d *
      ((if a = c then C.g d b else 0) - if a = d then C.g c b else 0) := by
  unfold rm connectionField gField giField
  rw [Schwarzschild.curvature_eq _ _ _ _ _ _ _ _ (smooth_chart C.m C.hm.le)
    (lapse_mul_lapseInv C.m C.hm.le),map_mul,C.sectional_eq,map_sub]
  simp only [apply_ite (C.value t),map_zero]
  rw [← C.g_eq t d b,← C.g_eq t c b]
  rfl

end
end Theory.EventGeometry.Orbital.Circle
