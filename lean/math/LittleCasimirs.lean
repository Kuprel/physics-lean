import math.PauliLubanski
import math.SpinCasimir

/-!
# Rest and light-ray components of the Pauli–Lubanski vector
-/
namespace Theory.PauliLubanski
open Complex
noncomputable section

open Matrix
def Jx := lie 1 0 0 0 0 0
def Jy := lie 0 1 0 0 0 0
def Jz := lie 0 0 1 0 0 0
def Kx := lie 0 0 0 1 0 0
def Ky := lie 0 0 0 0 1 0

/-- The two null rotations in the project's boost convention. -/
def A := Jy + Kx
def B := -Jx + Ky

def rest (m : ℝ) : Four := ![m,0,0,0]
def ray : Four := ![1,0,0,1]

theorem rest_formula (m : ℝ) (t : Four) :
    dual (rest m) t = (-(m*t 1)) • Jx + (-(m*t 2)) • Jy + (-(m*t 3)) • Jz := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dual,rest,Jx,Jy,Jz,lie]

theorem ray_formula (t : Four) :
    dual ray t = (t 0-t 3) • Jz + t 1 • B - t 2 • A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dual,ray,A,B,Jx,Jy,Jz,Kx,Ky,lie]

variable {R : Type*} [Ring R] [Algebra ℝ R]

theorem massive_square (D : Differential R) (m : ℝ) :
    square (reference (rest m) D) =
      -(m^2:ℝ) • (D Jx * D Jx + D Jy * D Jy + D Jz * D Jz) := by
  simp [square,Fin.sum_univ_four,sign,reference,rest_formula,e,
    smul_smul]
  module

theorem null_square (D : Differential R) :
    square (reference ray D) = -(D A * D A + D B * D B) := by
  simp [square,Fin.sum_univ_four,sign,reference,ray_formula,e]
  abel

theorem null_orthogonal (D : Differential R) (t : Four) (hA : D A = 0) (hB : D B = 0) :
    reference ray D t = pair ray t • D Jz := by
  simp [reference,ray_formula,hA,hB,pair_eq]
  simp [ray]

end
end Theory.PauliLubanski
