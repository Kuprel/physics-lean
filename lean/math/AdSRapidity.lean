import Mathlib
import math.Irreducible

/-!
# The hyperbolic metric on a future unit sheet

Changing the origin to y gives an ordinary spatial vector. Its Euclidean
inner product with another such vector gives the hyperbolic cosine law.
This supplies the triangle inequality and a frame for comparing finite data.
-/
namespace Theory
noncomputable section
set_option autoImplicit false
open Real
open scoped InnerProductSpace

@[ext]
structure Rapidity (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  time : ℝ
  vec : E
  pos : 0 < time
  unit : time^2 - ‖vec‖^2 = 1

namespace Rapidity
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def origin : Rapidity E := ⟨1,0,one_pos,by simp⟩

def pairing (x y : Rapidity E) : ℝ := x.time*y.time - ⟪x.vec,y.vec⟫_ℝ

theorem pairing_comm (x y : Rapidity E) : pairing x y = pairing y x := by
  rw [pairing, pairing, real_inner_comm, mul_comm]

theorem pairing_self (x : Rapidity E) : pairing x x = 1 := by
  rw [pairing,real_inner_self_eq_norm_sq,← sq,x.unit]

theorem large (x : Rapidity E) : ‖x.vec‖ < x.time := by
  nlinarith [x.unit,x.pos,norm_nonneg x.vec]

theorem pairing_pos (x y : Rapidity E) : 0 < pairing x y :=
  sub_pos.mpr ((real_inner_le_norm _ _).trans_lt
    (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos x.large.le y.large (norm_nonneg _) x.pos))

/-- The spatial coordinates of x in the frame centered at y. -/
def frame (y x : Rapidity E) : E :=
  x.vec - ((x.time + pairing x y)/(1+y.time)) • y.vec

theorem frame_inner (y x z : Rapidity E) :
    ⟪frame y x, frame y z⟫_ℝ = pairing x y*pairing z y - pairing x z := by
  have h : 1+y.time ≠ 0 := (add_pos one_pos y.pos).ne'
  have eq : ⟪y.vec,y.vec⟫_ℝ = y.time^2 - 1 := by
    rw [real_inner_self_eq_norm_sq]
    linarith [y.unit]
  simp only [frame, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [eq, real_inner_comm z.vec y.vec]
  unfold pairing
  field_simp
  ring

theorem frame_norm_sq (y x : Rapidity E) :
    ‖frame y x‖^2 = pairing x y ^ 2 - 1 := by
  rw [← real_inner_self_eq_norm_sq, frame_inner, pairing_self, sq]

theorem pairing_ge (x y : Rapidity E) : 1 ≤ pairing x y := by
  nlinarith [frame_norm_sq y x, sq_nonneg ‖frame y x‖, pairing_pos x y]

theorem pairing_eq_one (x y : Rapidity E) : pairing x y = 1 ↔ x = y := by
  refine ⟨fun h => ?_,fun e => e ▸ pairing_self _⟩
  have z : frame y x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
    rw [frame_norm_sq,h,one_pow,sub_self]))
  have a : x.vec = ((x.time+1)/(1+y.time)) • y.vec := by
    rw [frame,h] at z
    exact sub_eq_zero.mp z
  have k : x.time = y.time := by
    have b := y.pos
    rw [pairing, a, real_inner_smul_left, real_inner_self_eq_norm_sq,
      show ‖y.vec‖^2 = y.time^2-1 by linarith [y.unit]] at h
    field_simp at h
    nlinarith
  rw [k, add_comm y.time, div_self (add_pos one_pos y.pos).ne', one_smul] at a
  cases x
  cases y
  simp_all only

def length (x y : Rapidity E) := arcosh (pairing x y)

theorem length_nonneg (x y : Rapidity E) : 0 ≤ length x y := arcosh_nonneg (pairing_ge x y)

theorem length_cosh (x y : Rapidity E) : cosh (length x y) = pairing x y :=
  cosh_arcosh (pairing_ge x y)

theorem length_sinh (x y : Rapidity E) : sinh (length x y) = ‖frame y x‖ := by
  rw [length, sinh_arcosh (pairing_ge _ _), ← frame_norm_sq, sqrt_sq (norm_nonneg _)]

theorem length_comm (x y : Rapidity E) : length x y = length y x := by
  rw [length, pairing_comm, ← length]

theorem triangle (x y z : Rapidity E) : length x z ≤ length x y + length y z := by
  rw [length_comm y z]
  have h := (abs_le.mp (abs_real_inner_le_norm (frame y x) (frame y z))).1
  rw [frame_inner] at h
  rw [← abs_of_nonneg (length_nonneg x z),
    ← abs_of_nonneg (add_nonneg (length_nonneg x y) (length_nonneg z y)), ← cosh_le_cosh,
    cosh_add, length_cosh, length_cosh, length_cosh, length_sinh, length_sinh]
  linarith

instance : MetricSpace (Rapidity E) where
  dist := length
  dist_self x := by rw [length, pairing_self, arcosh_zero]
  dist_comm := length_comm
  dist_triangle := triangle
  eq_of_dist_eq_zero {x y} h :=
    (pairing_eq_one x y).mp ((arcosh_eq_zero_iff (pairing_ge x y)).mp h)

theorem cosh_dist (x y : Rapidity E) : cosh (dist x y) = pairing x y := length_cosh _ _

end Rapidity
end
end Theory

