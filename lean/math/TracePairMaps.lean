import math.TraceEnergyCore

/-!
# The quadratic trace and its adjoint between consecutive even or odd levels

The maps have full domain on a fixed energy level. The polynomial
representative evaluates their commutator on every vector there.
-/
namespace Theory.MatrixOscillator.PairMode
noncomputable section
set_option autoImplicit false
open CompletedFock
open scoped InnerProductSpace
variable {n p : ℕ} [NeZero n]

def create (n p : ℕ) [NeZero n] : Level n p →ₗ[ℂ] Level n (p+2) :=
  ((matrixVector n).comp ((multiply n).comp (read n p))).codRestrict _
    (fun x => homogeneous_level (multiply_grade (read_grade x)))

def destroy (h : 2 ≤ n) (p : ℕ) : Level n (p+2) →ₗ[ℂ] Level n p :=
  ((matrixVector n).comp ((lowerPair h).comp (read n (p+2)))).codRestrict _
    (fun x => homogeneous_level (lowerPair_grade h (read_grade x)))

theorem create_val (x : Level n p) :
    (create n p x).val = matrixVector n (multiply n (read n p x)) := rfl

theorem destroy_val (h : 2 ≤ n) (y : Level n (p+2)) :
    (destroy h p y).val = matrixVector n (lowerPair h (read n (p+2) y)) := rfl

theorem read_create (x : Level n p) :
    read n (p+2) (create n p x) = multiply n (read n p x) :=
  matrix_injective n (restore_read _)

theorem read_destroy (h : 2 ≤ n) (y : Level n (p+2)) :
    read n p (destroy h p y) = lowerPair h (read n (p+2) y) :=
  matrix_injective n (restore_read _)

theorem adjoint_poly (h : 2 ≤ n) (f g : singlets n) :
    ⟪matrixVector n (multiply n f),matrixVector n g⟫_ℂ =
      ⟪matrixVector n f,matrixVector n (lowerPair h g)⟫_ℂ := by
  change ⟪embed (matrixPower n 2 * f.val),embed g.val⟫_ℂ =
    ⟪embed f.val,embed (lap Prod.swap g.val)⟫_ℂ
  rw [lower_adjoint (e := Prod.swap) (fun _ => rfl) (matrix_homogeneous n 2),
    lower_square g.property]

theorem paired (h : 2 ≤ n) (x : Level n p) (y : Level n (p+2)) :
    ⟪create n p x,y⟫_ℂ = ⟪x,destroy h p y⟫_ℂ := by
  have e := adjoint_poly h (read n p x) (read n (p+2) y)
  rw [restore_read,restore_read] at e
  exact e

theorem commutator (h : 2 ≤ n) (x : Level n (p+2)) :
    destroy h (p+2) (create n (p+2) x) =
      (2 * (adjointDim n : ℂ) + 4 * ((p+2 : ℕ):ℂ)) • x + create n p (destroy h p x) := by
  apply read_injective
  rw [map_add,map_smul,read_destroy,read_create,read_create,read_destroy]
  apply Subtype.ext
  change lap Prod.swap (matrixPower n 2 * (read n (p+2) x).val) =
    (2 * (adjointDim n : ℂ) + 4 * ((p+2 : ℕ):ℂ)) • (read n (p+2) x).val +
    matrixPower n 2 * lap Prod.swap (read n (p+2) x).val
  exact lap_quadratic (read n _ x).property (read_grade x)

def vacuum (n : ℕ) : Level n 0 := ⟨empty n,homogeneous_level (f := 1) (MvPolynomial.isHomogeneous_one _ _)⟩

theorem vacuum_read (n : ℕ) [NeZero n] : read n 0 (vacuum n) = 1 :=
  matrix_injective n (restore_read _)

theorem vacuum_step (h : 2 ≤ n) :
    destroy h 0 (create n 0 (vacuum n)) = (2 * (adjointDim n : ℂ)) • vacuum n := by
  apply read_injective
  rw [read_destroy,read_create,map_smul,vacuum_read]
  apply Subtype.ext
  change lap Prod.swap (matrixPower n 2 * 1) = (2 * (adjointDim n : ℂ)) • (1 : Poly (Entry n))
  simpa [ladderStep] using lap_power (n := n) 0

end
end Theory.MatrixOscillator.PairMode
