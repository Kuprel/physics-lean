import math.DenseEffect
import math.MatrixSymbol
import math.HusimiBound

/-!
# The occupation operator at finite rank

The matrix and particle operators are built separately by Riesz
representation on their respective cores. Equality of their polynomial
symbols gives conjugacy on every vector, including arbitrary products
of these bounded observables.
-/
namespace Theory.MatrixOscillator
noncomputable section
set_option autoImplicit false
open CompletedFock DenseEffect
open scoped InnerProductSpace

variable {n : ℕ}

theorem particle_valid (n : ℕ) (z : ℂ) :
    Valid (particleVector n) (fun p q => particleSymbol p q z) := by
  refine ⟨particle_dense n, ?_, ?_, fun p q => Husimi.reverse _ _ _, ?_, ?_⟩
  · intro p q r
    have h : orbital (q+r) = orbital q + orbital r := smul_add _ _ _
    rw [particleSymbol, h, Husimi.add_right]
    rfl
  · intro p c q
    have h : orbital (c • q) = c • orbital q := smul_comm _ _ _
    rw [particleSymbol, h, Husimi.scalar_right]
    rfl
  · intro p q
    have e := Husimi.contraction (orbital_mem p).1 (orbital_mem q).1 z
    rw [orbital_embed, orbital_embed] at e
    exact e
  · intro p
    rw [particleSymbol, Husimi.self, Complex.ofReal_re]
    exact Husimi.nonneg _ _

def particleOccupation (n : ℕ) (z : ℂ) : ParticleSpace n →L[ℂ] ParticleSpace n :=
  (particle_valid n z).effect

theorem particle_read (p q : relative n) (z : ℂ) :
    ⟪particleVector n p,particleOccupation n z (particleVector n q)⟫_ℂ = particleSymbol p q z :=
  (particle_valid n z).pairing p q

variable [NeZero n]

theorem matrix_valid (n : ℕ) [NeZero n] (z : ℂ) :
    Valid (matrixVector n) (fun p q => matrixSymbol p q z) := by
  have h := particle_valid n z
  refine ⟨matrix_dense n, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q r
    simp only [symbol_match, map_add]
    exact h.add _ _ _
  · intro p c q
    simp only [symbol_match, map_smul]
    exact h.scale _ _ _
  · intro p q
    simp only [symbol_match]
    exact h.hermitian _ _
  · intro p q
    rw [symbol_match, ← (unitary n).norm_map, ← (unitary n).norm_map (matrixVector n q),
      unitary_apply, unitary_apply]
    exact h.bound _ _
  · intro p
    rw [symbol_match]
    exact h.nonneg _

def matrixOccupation (n : ℕ) [NeZero n] (z : ℂ) : MatrixSpace n →L[ℂ] MatrixSpace n :=
  (matrix_valid n z).effect

theorem matrix_read (p q : singlets n) (z : ℂ) :
    ⟪matrixVector n p,matrixOccupation n z (matrixVector n q)⟫_ℂ = matrixSymbol p q z :=
  (matrix_valid n z).pairing p q

theorem occupation_match (z : ℂ) (x : MatrixSpace n) :
    unitary n (matrixOccupation n z x) = particleOccupation n z (unitary n x) :=
  DenseEffect.compare (matrix_valid n z) (particle_valid n z) (unitary n)
    (correspondence n).toLinearMap unitary_apply (fun p q => symbol_match p q z) x

theorem occupation_vacuum (n : ℕ) [NeZero n] (z : ℂ) :
    ⟪empty n, matrixOccupation n z (empty n)⟫_ℂ = (vacuumProfile n z : ℂ) := by
  rw [empty, matrix_read, matrix_vacuum_density]

theorem occupation_word (l r : List (Letter n)) (z : ℂ) :
    ⟪matrixState l,matrixOccupation n z (matrixState r)⟫_ℂ = transition l r z := by
  rw [matrixState, matrixState, matrix_read, word_density]

end
end Theory.MatrixOscillator
