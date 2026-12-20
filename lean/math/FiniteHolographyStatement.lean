import math.DropletExperiment
import math.UnsolvedTargets

/-!
# A finite-rank scalar reconstruction problem

This is a separate, fully specified oscillator problem inspired by U23.
Its only quantifier over models is the integer rank. Both state spaces,
their dynamics, the bulk measurements and the boundary fields are fixed.
No correlation agreement or existence of a dictionary is assumed.
-/
namespace Theory.FiniteHolography
noncomputable section
set_option autoImplicit false
open MatrixOscillator HamiltonianDictionary SchrodingerMath.Series Filter Topology

variable {n : ℕ} [NeZero n]

/-- The same unitary must work for all times, closed fields,
bounded measurements and driven states. -/
structure Matches (D : Data n) (U : MatrixSpace n ≃ₗᵢ[ℂ] ParticleSpace n) : Prop where
  vacuum : U (empty n) = filled n
  time : ∀ t x, U ((matrixFlow n).U t x) = (particleFlow n).U t (U x)
  energy : Conjugates (Stone.generator (matrixFlow n)) (Stone.generator (particleFlow n)) U
  fields : ∀ (a : Letter n) (x z : MatrixSpace n),
    (x,z) ∈ (FieldGraph.field matrixState a).graph ↔ follows D a (U x) (U z)
  probes : ∀ i x, Tendsto (fun y => observed D y i (U x)) atTop
    (𝓝 (U (FieldGraph.probe matrixState i x)))
  driven : ∀ (J : Current n) (s t : ℝ) x,
    Tendsto (fun y =>
      solution (CompactDrive.drive (particleFlow n) (observed D y) J) s (U x) t) atTop
      (𝓝 (U (solution (CompactDrive.drive (matrixFlow n)
        (MatrixOscillator.probes matrixState) J) s x t)))

/-- Every limit used to define the observables and the response
must converge. The equivalence uses the repository's U23 predicate
with these specific data. -/
def ExactAt (n : ℕ) [NeZero n] : Prop :=
  (∃! D : Data n, Reads D) ∧
  ∀ D : Data n, Reads D →
    (∃! U : MatrixSpace n ≃ₗᵢ[ℂ] ParticleSpace n, Matches D U) ∧
    (∀ J : Current n, Tendsto (response D J) atTop (𝓝 (matrixZ J))) ∧
    matrixZ (n := n) (CompactDrive.silent _) = 1 ∧
    bulkZ D (CompactDrive.silent _) = 1 ∧
    UnsolvedTargets.duality (empty n) (filled n) (action (matrixFlow n)) (action (particleFlow n))
      (FieldGraph.probe matrixState) (observable D) matrixZ (bulkZ D)

/-- A closed proposition. Each rank comes with its own alphabet
of centered traces of degrees 2 through n. -/
def Exact : Prop :=
  ∀ (n : ℕ) (h : 2 ≤ n),
    letI : NeZero n := ⟨by omega⟩
    ExactAt n

end
end Theory.FiniteHolography
