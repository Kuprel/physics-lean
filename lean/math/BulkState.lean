import math.BulkCorrelations

/-!
# A common non-Gaussian, reflection-positive bulk moment limit

Every torus carries the full interaction. The state uses a single
ultrafilter along simultaneous mesh and volume removal. Its algebra
contains polynomials in all sampled bounded-density tests with uniformly
bounded mass. The correlation estimates hold in this same state.

No uniqueness of the cluster point or spacetime covariance is presumed.
Identifying continuum test functions modulo discretization and verifying
the remaining field axioms are separate issues.
-/
namespace Theory.BulkState
open QuarticGibbs QuarticLattice StableTilt SchwingerLimit Real Filter Topology
open MeasureTheory ProbabilityTheory
open SmearFourth (E)
open PolynomialComparison (X)
open BulkCorrelations (Sample)
open QuarticTori (sizes)
noncomputable section

abbrev Family := ∀ n, Space n → ℝ
variable {t : ℝ}

structure Good (t : ℝ) (F : Family) : Prop where
  obs : ∀ n, Observable (law n 1) (F n)
  moments : ∀ k : ℕ, ∃ B : ℝ, ∀ n, E t (fun x => (F n x^k)^2) ≤ B

open QuarticReflection MirrorState
open scoped ComplexConjugate

/-- The interaction occupies the entire growing square in this limit. -/
theorem cutoffs :
    Tendsto spacing (along sizes) (𝓝 0) ∧
    Tendsto (fun n => (Fintype.card (Axis n) : ℝ)*spacing n) (along sizes) atTop :=
  ⟨remove_cutoffs.1.mono_left ((refines sizes).trans QuarticTori.large),
    remove_cutoffs.2.mono_left ((refines sizes).trans QuarticTori.large)⟩

end
end Theory.BulkState
