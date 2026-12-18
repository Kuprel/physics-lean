import math.FiniteLaboratories
import math.FiniteRecords
import math.OperationalOdds
import math.SectorContinuity

/-!
# The state ball and perfect discrimination in the original laboratory

There is a single affine chart for all preparations and tests. The
existence of an available discriminator for antipodal states uses the
attainment of the discrimination endpoints. We do not assume every valid rule is available.
-/
namespace Theory
noncomputable section
open Set Metric StateCount QuantumTheory ModelOperations Reconstruction
open PairTables BitChart
open scoped RealInnerProductSpace

namespace BitBall
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (O : Operations V)

/-- An actual test in the catalogue gives yes on x and no on y. -/
def separates (x y : V) : Prop := ∃ e ∈ O.effects, e x = 1 ∧ e y = 0

/-- The chart, including its predictions for the available tests.
Only its restriction to normalized preparations needs to be injective. -/
structure Represents {d : ℕ} (K : V →ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) : Prop where
  states : BijOn K O.states (closedBall 0 1)
  pure : K '' O.states.extremePoints ℝ = sphere 0 1
  opposite : ∀ x ∈ O.states, ∀ y ∈ O.states,
    separates O x y ↔ K y = -K x ∧ ‖K x‖ = 1
  probability : ∀ e ∈ O.effects, ∀ x ∈ O.states, ∀ y ∈ O.states, e x = 1 → e y = 0 →
    ∀ z ∈ O.states, e z = (1 + ⟪K x, K z⟫) / 2

theorem Represents.no_three {d : ℕ} {K : V →ᵃ[ℝ] EuclideanSpace ℝ (Fin d)}
    (h : Represents O K) {x y z : V} (hx : x ∈ O.states) (hy : y ∈ O.states)
    (hz : z ∈ O.states) :
    ¬ (separates O x y ∧ separates O x z ∧ separates O y z) := by
  rintro ⟨xy,xz,yz⟩
  have eq : K y = K z :=
    ((h.opposite x hx y hy).mp xy).1.trans ((h.opposite x hx z hz).mp xz).1.symm
  obtain ⟨e,_,one,zero⟩ := yz
  exact one_ne_zero (one.symm.trans ((congrArg e (h.states.injOn hy hz eq)).trans zero))

theorem pure_image {W : Type*} [AddCommGroup W] [Module ℝ W] (T : V ≃ᵃ[ℝ] W) (S : Set V) :
    T '' S.extremePoints ℝ = (T '' S).extremePoints ℝ := by
  ext b
  obtain ⟨a,rfl⟩ := T.surjective b
  have im : ∀ x y, T '' openSegment ℝ x y = openSegment ℝ (T x) (T y) :=
    image_openSegment ℝ T.toAffineMap
  simp only [mem_extremePoints, T.surjective.forall, T.injective.mem_set_image,
    T.injective.eq_iff, ← im]
end BitBall
end
end Theory
