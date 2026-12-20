import math.EventOrbitInverse
import math.EventReadingTolerance

/-!
# Stability of the tidal ratio

A symmetric matrix changes a unit vector's quadratic reading by at
most its maximum absolute row sum. Test the two extreme directions
in each measured frame without aligning the frames.
-/
namespace Theory.EventGeometry.Orbital
noncomputable section
open Matrix JacobiEvolution.Coupled.Full
open scoped Matrix.Norms.Operator

theorem rayleigh (M : Mat) (s : M.IsSymm) (x : Axis) (n : x ⬝ᵥ x = 1) :
    |x ⬝ᵥ M *ᵥ x| ≤ ‖M‖ := by
  let f (i j : Fin 3) := (x i)^2 * |M i j|
  have step (i j : Fin 3) : |x i * (M i j * x j)| ≤ (f i j + f j i)/2 := by
    simp only [f,s.apply i j,abs_mul]
    have a : 2 * |x i| * |x j| ≤ x i^2 + x j^2 := by
      nlinarith [sq_nonneg (|x i|-|x j|),sq_abs (x i),sq_abs (x j)]
    linarith only [mul_le_mul_of_nonneg_right a (abs_nonneg (M i j))]
  have z : ∑ i, ∑ j, f i j ≤ ‖M‖ := by
    have w (i : Fin 3) : ∑ j, f i j ≤ (x i*x i)*‖M‖ := by
      simp only [f,← Finset.mul_sum,← sq]
      exact mul_le_mul_of_nonneg_left (row_sum M i) (sq_nonneg _)
    exact (Finset.sum_le_sum (fun i _ => w i)).trans
      (by rw [← Finset.sum_mul,← dotProduct,n,one_mul])
  have e : ∑ i, ∑ j, f j i = ∑ i, ∑ j, f i j := Finset.sum_comm
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_sum (fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => step i j)))).trans ?_
  simp only [← Finset.sum_div,Finset.sum_add_distrib,e]
  linarith

theorem rotated_dot (Q : Mat) (o : Q*Qᵀ = 1) (x : Axis) :
    (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ x := by
  rw [← vecMul_transpose Q x,← dotProduct_mulVec,← mulVec_transpose,
    mulVec_mulVec,transpose_transpose,mul_eq_one_comm.mp o,one_mulVec]

theorem diagonal_value (a b : ℝ) (Q : Mat) (x : Axis) :
    x ⬝ᵥ (Qᵀ * diagonal a b * Q) *ᵥ x =
    (Q *ᵥ x) ⬝ᵥ diagonal a b *ᵥ (Q *ᵥ x) := by
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]

namespace InFrame
variable {K L : Mat} {C D : Circle}

theorem endpoints (k : InFrame K C) :
    K.IsSymm ∧ (∀ x : Axis, x ⬝ᵥ x = 1 →
      -(C.a+C.b) ≤ x ⬝ᵥ K *ᵥ x ∧ x ⬝ᵥ K *ᵥ x ≤ C.b) ∧
    (∃ x : Axis, x ⬝ᵥ x = 1 ∧ x ⬝ᵥ K *ᵥ x = -(C.a+C.b)) ∧
    (∃ y : Axis, y ⬝ᵥ y = 1 ∧ y ⬝ᵥ K *ᵥ y = C.b) := by
  obtain ⟨Q,o,rfl⟩ := k
  refine ⟨?_,?_,?_,?_⟩
  · have e : (diagonal C.a C.b)ᵀ = diagonal C.a C.b := Matrix.isSymm_diagonal _
    simp only [IsSymm,transpose_mul,transpose_transpose,e,Matrix.mul_assoc]
  · intro x n
    rw [diagonal_value,quadratic]
    generalize hy : Q *ᵥ x = y
    have h : y 0^2+y 1^2+y 2^2 = 1 := by
      have v := (rotated_dot Q o x).trans n
      rw [hy] at v
      simpa [dotProduct,Fin.sum_univ_three,sq] using v
    have p := C.a_pos
    have q := C.a_lt_b
    constructor
    · nlinarith only [congrArg (fun z => (C.a+C.b)*z) h,
        mul_nonneg (show 0 ≤ C.a+2*C.b by linarith) (sq_nonneg (y 1)),
        mul_nonneg (show 0 ≤ 2*C.a+C.b by linarith) (sq_nonneg (y 2))]
    · nlinarith only [congrArg (fun z => C.b*z) h,
        mul_nonneg (show 0 ≤ C.a+2*C.b by linarith) (sq_nonneg (y 0)),
        mul_nonneg (sub_nonneg.mpr q.le) (sq_nonneg (y 2))]
  · refine ⟨Qᵀ *ᵥ ![1,0,0],?_,?_⟩
    · rw [rotated_dot Qᵀ (by rw [transpose_transpose,mul_eq_one_comm.mp o])]
      simp [dotProduct,Fin.sum_univ_three]
    · rw [diagonal_value,mulVec_mulVec,o,one_mulVec,quadratic]; simp
  · refine ⟨Qᵀ *ᵥ ![0,1,0],?_,?_⟩
    · rw [rotated_dot Qᵀ (by rw [transpose_transpose,mul_eq_one_comm.mp o])]
      simp [dotProduct,Fin.sum_univ_three]
    · rw [diagonal_value,mulVec_mulVec,o,one_mulVec,quadratic]; simp

end InFrame
end
end Theory.EventGeometry.Orbital
