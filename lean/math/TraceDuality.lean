import math.TraceDomains
import math.CompactDrive

/-!
# An exact dictionary for the two relative oscillators

This specializes the bulk–boundary comparison predicate to the traceless
matrix singlets and the translation-invariant alternating oscillator.
The sources drive the four bounded blocks of each field graph.
The interpretation of these oscillators as sectors of physical theories
is a separate question.
-/
namespace Theory.MatrixOscillator
noncomputable section
set_option autoImplicit false
open HamiltonianDictionary

abbrev Current (n : ℕ) := CompactDrive.Source (FieldGraph.Probe (Letter n))

def probes {I H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (v : List I → H) (a : FieldGraph.Probe I) : H →L[ℂ] H :=
  GraphDictionary.block (FieldGraph.graph v a.1) a.2.1 a.2.2

variable {n : ℕ} [NeZero n]

def matrixZ (J : Current n) := CompactDrive.functional (matrixFlow n)
  (probes matrixState) (empty n) J

def particleZ (J : Current n) := CompactDrive.functional (particleFlow n)
  (probes particleState) (filled n) J

theorem source_match (J : Current n) : matrixZ J = particleZ J := by
  rw [matrixZ, particleZ, ← vacuum_map]
  exact CompactDrive.matching _ _ _ time (dictionary n).2

theorem zero_current (n : ℕ) [NeZero n] :
    matrixZ (n := n) (CompactDrive.silent _) = 1 ∧
    particleZ (n := n) (CompactDrive.silent _) = 1 :=
  ⟨CompactDrive.normalized _ _ _ (norm_empty n), CompactDrive.normalized _ _ _ (norm_filled n)⟩

theorem oscillator_duality (n : ℕ) [NeZero n] :
    CyclicDictionary.Duality (empty n) (filled n) (action (matrixFlow n)) (action (particleFlow n))
      (FieldGraph.probe matrixState) (FieldGraph.probe particleState) (matrixZ (n := n)) (particleZ (n := n)) :=
  ⟨unitary n, vacuum_map n, time, (dictionary n).2, source_match⟩

theorem unique_implementation (n : ℕ) [NeZero n] :
    ∃! U : MatrixSpace n ≃ₗᵢ[ℂ] ParticleSpace n,
      FieldGraph.Implements matrixState particleState (matrixFlow n) (particleFlow n) U :=
  ((FieldGraph.graph_duality (matrix_core n) (particle_core n)).mp (oscillator_duality n)).1

end
end Theory.MatrixOscillator
