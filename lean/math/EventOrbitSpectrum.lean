import math.EventOrbitJacobi

/-!
# Tidal spectrum of a circular geodesic

Compute both positive eigenvalues and the negative one directly from
curvature. Their ratio is dimensionless and determines compactness.
-/
namespace Theory.EventGeometry.Orbital
noncomputable section
open Matrix

abbrev Axis := Fin 3 → ℝ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

def rest (x : Axis) : V := ![0,x 0,x 1,x 2]

def diagonal (a b : ℝ) : Mat := Matrix.diagonal ![-(a+b),b,a]

theorem quadratic (a b : ℝ) (x : Axis) :
    x ⬝ᵥ diagonal a b *ᵥ x = -(a+b)*(x 0)^2 + b*(x 1)^2 + a*(x 2)^2 := by
  simp [diagonal,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Matrix.diagonal_apply]
  ring

theorem boosted (O : Observer) (x : Axis) :
    Circle.wedges (O.boost (rest x)) (O.boost ![1,0,0,0]) =
      -(2+3*O.w^2)*x 0^2 + (1+3*O.w^2)*x 1^2 + x 2^2 := by
  simp [Circle.wedges,Observer.boost,rest]
  linear_combination ((x 1)^2 - 2*(x 0)^2 + (O.g^2-O.w^2+1)*(x 2)^2) * O.norm

namespace Circle
variable (C : Circle)

def b := C.a * (1+3*C.w^2)

theorem a_pos : 0 < C.a := div_pos C.hm (pow_pos C.hr 3)

theorem a_lt_b : C.a < C.b := by
  rw [b,lt_mul_iff_one_lt_right C.a_pos]
  linarith [sq_pos_of_pos C.w_pos]

theorem b_pos : 0 < C.b := C.a_pos.trans C.a_lt_b

theorem quotient : C.a/C.b = C.z := by
  rw [div_eq_iff C.b_pos.ne',b]
  have e := C.w_rule
  have k : 1 - C.z - 3*C.u = 0 := by rw [z]; ring
  linear_combination -3*C.a * e + C.a * k

theorem curvature_diagonal (t : ℝ) (x : Axis) :
    C.tide t (C.rider.boost (rest x)) (C.rider.boost ![1,0,0,0]) =
      x ⬝ᵥ diagonal C.a C.b *ᵥ x := by
  rw [C.tide_eq,boosted,quadratic]
  simp only [rider,b]
  ring

end Circle
end
end Theory.EventGeometry.Orbital
