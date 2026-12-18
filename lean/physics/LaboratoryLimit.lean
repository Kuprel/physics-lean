import math.LaboratoryLimit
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

def average (a : A) (n : ℕ) := (matrix rules P n * P.eval n a).trace

theorem conjugate (a : A) (n : ℕ) :
    average rules P (star a) n = star (average rules P a n) := by
  rw [average,average,← trace_conjTranspose,conjTranspose_mul,
    (physical rules P n).1.isHermitian.eq,trace_mul_comm,map_star,star_eq_conjTranspose]

theorem nonnegative (a : A) (n : ℕ) : 0 ≤ (average rules P (star a * a) n).re := by
  rw [average,map_mul,map_star,star_eq_conjTranspose,← Matrix.mul_assoc,trace_mul_cycle]
  exact (Complex.nonneg_iff.mp
    (((physical rules P n).1.mul_mul_conjTranspose_same _).trace_nonneg)).1

def converges := ∀ a, ∃ z, Tendsto (average rules P a) atTop (𝓝 z)

/-- All linearity, adjoint, normalization and positivity laws are
inherited from the finite laboratories. -/
def limit (h : converges rules P) : State A where
  mean := {
    toFun a := (h a).choose
    map_add' a b := by
      apply tendsto_nhds_unique (h (a+b)).choose_spec
      apply ((h a).choose_spec.add (h b).choose_spec).congr'
      exact Eventually.of_forall fun n => by simp [average,Matrix.mul_add]
    map_smul' c a := by
      apply tendsto_nhds_unique (h (c • a)).choose_spec
      apply ((h a).choose_spec.const_smul c).congr'
      exact Eventually.of_forall fun n => by simp [average]
  }
  unit := by
    apply tendsto_nhds_unique (h 1).choose_spec
    have eq (n : ℕ) : average rules P 1 n = 1 := by
      rw [average,map_one,Matrix.mul_one,(physical rules P n).2]
    rw [funext eq]
    exact tendsto_const_nhds
  hermitian a := by
    apply tendsto_nhds_unique (h (star a)).choose_spec
    exact (h a).choose_spec.star.congr' (Eventually.of_forall fun n => (conjugate rules P a n).symm)
  positive a := ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (h (star a * a)).choose_spec)
    (Eventually.of_forall (nonnegative rules P a))

theorem moments (h : converges rules P) (a : A) :
    Tendsto (average rules P a) atTop (𝓝 ((limit rules P h).mean a)) :=
  (h a).choose_spec
end Experiments
end
end Theory.LaboratoryLimit
