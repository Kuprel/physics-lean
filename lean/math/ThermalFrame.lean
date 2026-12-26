import math.BTZDevelopment

/-!
# The invariant quadratic reading on two by two real matrices

Choose time units by assigning −1 to the identity. Invariance under
changes of the first determinant-one frame already forces the entire
quadratic form, including its values on singular tangent matrices.
-/
namespace Theory.ThermalCircle.Frame
noncomputable section
set_option autoImplicit false
open Matrix AdSGlobal
open QuadraticMap (polar linMulLin)

def measurement : QuadraticForm ℝ Mat :=
  linMulLin (entryLinearMap ℝ ℝ 0 1) (entryLinearMap ℝ ℝ 1 0) -
    linMulLin (entryLinearMap ℝ ℝ 0 0) (entryLinearMap ℝ ℝ 1 1)

theorem measure_eq (X : Mat) : measurement X = -X.det := by
  simp [measurement,det_fin_two]

def FrameLaw (Q : QuadraticForm ℝ Mat) := Q 1 = -1 ∧
  ∀ A X : Mat, A.det = 1 → Q (A * X) = Q X

theorem exists_measure : FrameLaw measurement := by
  refine ⟨by rw [measure_eq,det_one],fun A X h => ?_⟩
  rw [measure_eq,measure_eq,det_mul,h,one_mul]

def first (x y : ℝ) : Mat := !![x,y;0,0]
def second (x y : ℝ) : Mat := !![0,0;x,y]

variable {Q : QuadraticForm ℝ Mat}

theorem FrameLaw.first_null (h : FrameLaw Q) (x y : ℝ) : Q (first x y) = 0 := by
  have f := h.2 !![2,0;0,1/2] (first x y) (by norm_num [det_fin_two])
  rw [show !![(2:ℝ),0;0,1/2] * first x y = (2:ℝ) • first x y by
    ext i j; fin_cases i <;> fin_cases j <;> simp [first,Matrix.mul_apply,Fin.sum_univ_two],
    QuadraticMap.map_smul,smul_eq_mul] at f
  linarith

theorem FrameLaw.second_null (h : FrameLaw Q) (x y : ℝ) : Q (second x y) = 0 := by
  have f := h.2 !![1/2,0;0,2] (second x y) (by norm_num [det_fin_two])
  rw [show !![(1/2:ℝ),0;0,2] * second x y = (2:ℝ) • second x y by
    ext i j; fin_cases i <;> fin_cases j <;> simp [second,Matrix.mul_apply,Fin.sum_univ_two],
    QuadraticMap.map_smul,smul_eq_mul] at f
  linarith

theorem FrameLaw.alternating (h : FrameLaw Q) (x y : ℝ) :
    polar Q (first x y) (second x y) = 0 := by
  have a := h.2 !![1,0;1,1] (first x y) (by norm_num [det_fin_two])
  rw [show !![(1:ℝ),0;1,1] * first x y = first x y + second x y by
    ext i j; fin_cases i <;> fin_cases j <;> simp [first,second,Matrix.mul_apply,Fin.sum_univ_two],
    QuadraticMap.map_add Q,h.second_null,add_zero,add_eq_left] at a
  exact a

theorem expand_polar (Q : QuadraticForm ℝ Mat) (x y z w : ℝ) :
    polar Q (first x y) (second z w) =
      x*(z*polar Q (first 1 0) (second 1 0) + w*polar Q (first 1 0) (second 0 1)) +
      y*(z*polar Q (first 0 1) (second 1 0) + w*polar Q (first 0 1) (second 0 1)) := by
  conv_lhs =>
    rw [show first x y = x • first 1 0 + y • first 0 1 by
      ext i j; fin_cases i <;> fin_cases j <;> simp [first],
      show second z w = z • second 1 0 + w • second 0 1 by
      ext i j; fin_cases i <;> fin_cases j <;> simp [second]]
  simp only [QuadraticMap.polar_add_left,QuadraticMap.polar_smul_left,
    QuadraticMap.polar_add_right,QuadraticMap.polar_smul_right,smul_eq_mul]
  ring

theorem FrameLaw.forced (h : FrameLaw Q) (X : Mat) : Q X = -X.det := by
  have t : polar Q (first 1 0) (second 0 1) = -1 := by
    rw [polar,h.first_null,h.second_null,sub_zero,sub_zero,← h.1]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [first,second]
  have f := h.alternating 1 1
  rw [expand_polar,t,h.alternating,h.alternating] at f
  have a : polar Q (first 0 1) (second 1 0) = 1 := by linarith
  conv_lhs =>
    rw [show X = first (X 0 0) (X 0 1) + second (X 1 0) (X 1 1) by
      ext i j; fin_cases i <;> fin_cases j <;> simp [first,second]]
  rw [QuadraticMap.map_add Q,h.first_null,h.second_null,expand_polar,t,a,
    h.alternating,h.alternating,det_fin_two]
  ring

theorem unique : ∃! Q : QuadraticForm ℝ Mat, FrameLaw Q := by
  refine ⟨measurement,exists_measure,fun Q h => ?_⟩
  ext X
  rw [h.forced,measure_eq]

end
end Theory.ThermalCircle.Frame
