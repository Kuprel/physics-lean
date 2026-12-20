import math.EventOrbitParallel
import math.EventOrbitInverse
import math.CoupledDynamics

/-!
# A laboratory transported along the orbit

A fixed orthogonal change of axes is allowed at preparation. In these
axes the whole matrix history is obtained by evaluating the Riemann
tensor on the parallel frame. Use the existing three-dimensional
Gaussian Jacobi experiment for this history.
-/
namespace Theory.EventGeometry.Orbital
noncomputable section
open Matrix JacobiEvolution JacobiEvolution.Coupled Set
open scoped Matrix.Norms.Operator

namespace Circle
variable (C : Circle) (Q : Mat)

def matrix (t : ℝ) : Mat :=
  (C.rotate t * Q)ᵀ * diagonal C.a C.b * (C.rotate t * Q)

theorem isCurvature (t : ℝ) (x : Axis) :
    x ⬝ᵥ C.matrix Q t *ᵥ x =
    C.contraction t (C.parallelFrame (Q *ᵥ x) t) C.velocityVector := by
  change _ = C.tide t (C.rider.boost (rest (C.rotate t *ᵥ Q *ᵥ x)))
    (C.rider.boost ![1,0,0,0])
  rw [C.curvature_diagonal,Matrix.mulVec_mulVec]
  unfold matrix
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

theorem in_frame (o : Q * Qᵀ = 1) (t : ℝ) : InFrame (C.matrix Q t) C := by
  refine ⟨C.rotate t * Q,?_,rfl⟩
  rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (C.rotate t) Q,o,mul_one,C.orthogonal]

theorem continuous_rotate : Continuous C.rotate := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [rotate] <;> fun_prop

theorem continuous_matrix_path : Continuous (C.matrix Q) := by
  have e := C.continuous_rotate
  unfold matrix
  fun_prop

theorem symmetric (t : ℝ) : (C.matrix Q t).IsSymm := by
  have e : (diagonal C.a C.b)ᵀ = diagonal C.a C.b := Matrix.isSymm_diagonal _
  unfold Matrix.IsSymm matrix
  simp only [transpose_mul,transpose_transpose,e,Matrix.mul_assoc]

def experiment : Tidal 3 := ⟨C.matrix Q,C.continuous_matrix_path Q,C.symmetric Q⟩

theorem sample_exists (j : Fin 3) (o : Q * Qᵀ = 1) :
    ∃ (I : Set ℝ) (P : I → Report 3), Describes j P (C.experiment Q) Subtype.val ∧
      ∀ e : I, InFrame (force j P (time j P e)) C := by
  obtain ⟨I,d⟩ := some_branch j (C.experiment Q)
  refine ⟨I,_,d,fun e => ?_⟩
  rw [d.elapsed,d.recovery (mem_range_self e)]
  exact C.in_frame Q o _

end Circle

variable {E : Type*} {j : Fin 3} {P : E → Report 3} {C : Circle} {τ : E → ℝ}

/-- The model hypothesis. Neither the axes Q, the parameters of the
circle nor the proper times are arguments of the estimators. -/
def Lab (j : Fin 3) (P : E → Report 3) (C : Circle) (τ : E → ℝ) :=
  ∃ Q : Mat, Q * Qᵀ = 1 ∧ Describes j P (C.experiment Q) τ

def measured (j : Fin 3) (P : E → Report 3) (e : E) := force j P (time j P e)
def reading (j : Fin 3) (P : E → Report 3) (e : E) := ratio (measured j P e)

namespace Lab
variable (d : Lab j P C τ)
include d

theorem clock : time j P = τ := by
  obtain ⟨_,_,h⟩ := d
  exact h.elapsed

theorem measured_frame (e : E) : InFrame (measured j P e) C := by
  obtain ⟨Q,o,h⟩ := d
  rw [measured,h.elapsed,h.recovery (mem_range_self e)]
  exact C.in_frame Q o _

theorem recovered (e : E) : reading j P e = C.z := (d.measured_frame e).ratio_eq

theorem constant (e f : E) : reading j P e = reading j P f := by
  rw [d.recovered,d.recovered]

end Lab
end
end Theory.EventGeometry.Orbital
