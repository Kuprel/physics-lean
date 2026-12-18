import math.EuclideanGamma

/-!
# Euclidean spin trace for the axial current

Use orientation 0123, covariant derivative ∂−iqA, and the chirality
matrix diag(1,1,−1,−1). The two chiral blocks see opposite combinations
of the electric and magnetic components.
-/
namespace Theory.Axial
open QEDScattering (Four SpinMatrix)
open QEDLoop (γ parity)
open Matrix
open Complex (I)
noncomputable section

abbrev Index := Fin 4
abbrev Form := Index → Index → ℝ

def pf (F : Form) := F 0 1 * F 2 3 - F 0 2 * F 1 3 + F 0 3 * F 1 2

def grade : SpinMatrix →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M 0 0 + M 1 1 - M 2 2 - M 3 3
      map_add' := by intros; simp; ring
      map_smul' := by intros; simp; ring }

theorem grade_def (M : SpinMatrix) : grade M = M 0 0 + M 1 1 - M 2 2 - M 3 3 := rfl

theorem grade_trace (M : SpinMatrix) : grade M = Matrix.trace (parity * M) := by
  simp [grade_def,Matrix.trace,Matrix.diag,parity,Fin.sum_univ_four]
  ring

@[simp] theorem grade_one : grade 1 = 0 := by simp [grade_def]

theorem anti (i : Index) : γ i * parity = -(parity * γ i) := by
  simpa only [QEDLoop.sl_unit] using QEDLoop.flip (QEDLoop.unit i)

def spin (q : ℝ) (F : Form) : SpinMatrix :=
  ∑ i : Index, ∑ j : Index, if i < j then
    (-I * (q:ℂ) * F i j) • (γ i * γ j) else 0

def blocks (a b c d e f : ℂ) : SpinMatrix :=
  !![c, a-I*b, 0, 0;
     a+I*b, -c, 0, 0;
     0, 0, f, d-I*e;
     0, 0, d+I*e, -f]

theorem quadratic (a b c d e f : ℂ) :
    grade (blocks a b c d e f * blocks a b c d e f) =
      2 * (a^2+b^2+c^2-d^2-e^2-f^2) := by
  simp [grade_def,blocks]
  linear_combination 2*(e^2 - b^2)*Complex.I_sq

set_option maxHeartbeats 1400000 in
theorem spin_blocks (q : ℝ) (F : Form) :
    spin q F = blocks
      (q*((F 0 1:ℂ)+F 2 3)) (q*((F 0 2:ℂ)-F 1 3)) (q*((F 0 3:ℂ)+F 1 2))
      (q*(-(F 0 1:ℂ)+F 2 3)) (q*(-(F 0 2:ℂ)-F 1 3)) (q*(-(F 0 3:ℂ)+F 1 2)) := by
  norm_num [spin,Fin.sum_univ_four,γ,QEDLoop.factor,Soft.gam,Soft.g0,Soft.g1,Soft.g2,Soft.g3,
    Matrix.smul_mul,Matrix.mul_smul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blocks] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring

@[simp] theorem grade_spin (q : ℝ) (F : Form) : grade (spin q F) = 0 := by
  rw [spin_blocks]
  simp [blocks, grade_def]

theorem grade_square (q : ℝ) (F : Form) :
    grade (spin q F * spin q F) = Complex.ofReal (8 * q^2 * pf F) := by
  rw [spin_blocks,quadratic,pf]
  push_cast
  ring

end
end Theory.Axial
