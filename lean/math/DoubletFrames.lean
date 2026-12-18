import math.AxialSpin
import math.EuclideanSquare
import math.SpinFrameCalculus

/-!
# Round four-sphere with the chiral spin connection

Take the four rotations into the fifth direction in the spin
representation. The vertical directions are the six bivectors. The
auxiliary doublet is the dual of the upper two-component spin space.
-/
namespace Theory.Doublet
open FrameCalculus Matrix
open QEDLoop (γ parity Bundle)
open scoped Matrix.Norms.L2Operator
noncomputable section
abbrev I₄ := Fin 4
abbrev V := Bundle (Fin 2)
abbrev Two := Matrix (Fin 2) (Fin 2) ℂ

def horizontal (i : I₄) : M := (1/2:ℝ) • (γ i * parity)
def vertical (i j : I₄) : M := (1/2:ℝ) • (γ i * γ j)
def front : Fin 2 → I₄ := ![0,1]
def gauge (i j : I₄) : Two := (vertical i j).submatrix front front
def seed : V := !![1,0;0,1;0,0;0,0]
def curvature (v : V) (i j : I₄) := vertical i j * v - v * gauge i j
def orbit := frames horizontal

theorem hermitian (i : I₄) : (γ i)ᴴ = γ i := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [γ,QEDLoop.factor,Soft.gam,Soft.g0,Soft.g1,Soft.g2,Soft.g3]

theorem parity_star : parityᴴ = parity := by
  simp [parity]
  intro i
  fin_cases i <;> simp
theorem parity_sq : parity * parity = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [parity]

theorem skew (i : I₄) : star (horizontal i) = -horizontal i := by
  rw [horizontal,Matrix.star_eq_conjTranspose,conjTranspose_smul,conjTranspose_mul,
    hermitian,parity_star,Axial.anti,star_trivial,smul_neg,neg_neg]

theorem product (i j : I₄) :
    horizontal i * horizontal j = (-(1/4):ℝ) • (γ i * γ j) := by
  have h : parity * γ j = -(γ j * parity) := by rw [Axial.anti,neg_neg]
  rw [horizontal,horizontal,smul_mul_smul_comm,Matrix.mul_assoc,
    ← Matrix.mul_assoc parity,h,Matrix.neg_mul,Matrix.mul_assoc _ parity,parity_sq,
    Matrix.mul_one,Matrix.mul_neg,smul_neg,neg_smul]
  norm_num

theorem frame_bracket {i j : I₄} (h : i < j) :
    horizontal i * horizontal j - horizontal j * horizontal i = -vertical i j := by
  rw [product,product,QEDLoop.reverse_gamma h.ne,vertical]
  module

theorem vertical_skew {i j : I₄} (h : i < j) : (vertical i j)ᴴ = -vertical i j := by
  rw [vertical,conjTranspose_smul,conjTranspose_mul,hermitian,hermitian,
    QEDLoop.reverse_gamma h.ne,star_trivial,smul_neg]

theorem gauge_skew {i j : I₄} (h : i < j) : (gauge i j)ᴴ = -gauge i j := by
  rw [gauge,conjTranspose_submatrix,vertical_skew h]
  rfl

theorem gauge_trace {i j : I₄} (h : i < j) : (gauge i j).trace = 0 := by
  fin_cases i <;> fin_cases j <;> first | contradiction | skip
  all_goals
    norm_num [gauge,front,vertical,Matrix.trace,Matrix.diag,Fin.sum_univ_two,
      γ,QEDLoop.factor,Soft.gam,Soft.g0,Soft.g1,Soft.g2,Soft.g3,Matrix.smul_mul,Matrix.mul_smul]


theorem gauge_entries (i j : I₄) : gauge i j =
    !![vertical i j 0 0,vertical i j 0 1;vertical i j 1 0,vertical i j 1 1] := by
  ext r c
  fin_cases r <;> fin_cases c <;> rfl

set_option maxHeartbeats 800000 in
theorem invariant {i j : I₄} (h : i < j) : curvature seed i j = 0 := by
  fin_cases i <;> fin_cases j <;> first | contradiction | skip
  all_goals
    norm_num [curvature,seed,gauge_entries,vertical,γ,QEDLoop.factor,Soft.gam,Soft.g0,
      Soft.g1,Soft.g2,Soft.g3,Matrix.smul_mul,Matrix.mul_smul,sub_eq_zero]
  all_goals
    ext r c
    fin_cases r <;> fin_cases c <;> rfl

end
end Theory.Doublet
