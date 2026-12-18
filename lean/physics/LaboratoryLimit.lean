import math.StateLimit
import physics.QuantumConsequences

namespace Theory.LaboratoryLimit
open Filter Topology Matrix QuantumConsequences QuantumTheory QubitFromModel
  StateAutomorphisms
open scoped ComplexOrder
noncomputable section

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

section Experiments
variable {F : ℕ → StateCount.System} {V G H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)}
    {S : Set V} {M : Model ρ S F H} {ops : Family F}

variable (rules : Rules M ops) (P : Samples ops A)

def matrix (n : ℕ) :=
  (coordinates rules (show 1 ≤ P.size n + 1 by omega)).choose (P.prepare n)

theorem physical (n : ℕ) : matrix rules P n ∈ densities (Fin (P.size n+1)) :=
  (coordinates rules (show 1 ≤ P.size n + 1 by omega)).choose_spec.states.mapsTo (P.allowed n)

/-- The laboratory selects a density matrix. All state laws then
follow from the matrix representation. -/
def finiteState (n : ℕ) : State A := State.ofMatrix (physical rules P n) (P.eval n)

def average (a : A) (n : ℕ) := (finiteState rules P n).mean a

theorem conjugate (a : A) (n : ℕ) :
    average rules P (star a) n = star (average rules P a n) :=
  (finiteState rules P n).hermitian a

theorem nonnegative (a : A) (n : ℕ) : 0 ≤ (average rules P (star a * a) n).re :=
  (finiteState rules P n).positive a

def converges := State.ConvergesAlong (finiteState rules P) atTop

def limit (h : converges rules P) : State A :=
  State.pointwiseLimit (finiteState rules P) atTop h

theorem moments (h : converges rules P) (a : A) :
    Tendsto (average rules P a) atTop (𝓝 ((limit rules P h).mean a)) :=
  State.tendsto_mean (finiteState rules P) atTop h a
end Experiments
end
end Theory.LaboratoryLimit
