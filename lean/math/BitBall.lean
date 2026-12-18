import math.FiniteLaboratories
import math.ObservedTests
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

section
open Laboratory

variable {F : ℕ → System} {T : Tomography F} {L : Labs T} (D : Dynamics L)
  {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {S : Set X} (C : WeightedChart (F 2) S) (hi : (interior S).Nonempty)
  (cal : UnitOnBase (L.tests 2).weight C)
local notation "R" => WeightedReachability.read C
local notation "O" => observed D 2
local notation "E" => EuclideanSpace ℝ (Fin (Module.finrank ℝ X))

include hi cal

/-- Every linear test gives an affine function on the measured span. -/
theorem test_function (e : Module.Dual ℝ (F 2).Space) :
    ∃ f : X →ᵃ[ℝ] ℝ, ∀ x ∈ (O).states, f (R x) = e x := by
  let L := bitEquiv C hi
  obtain ⟨f,eq⟩ := (weightedRule.trans L.dualMap).surjective e
  change homog C f = e at eq
  refine ⟨f, fun x hx => ?_⟩
  rw [← eq]
  exact (homog_unit C f (Prod.ext (cal x hx) rfl)).symm

/-- Pull a ball chart back to the original states, including its
extreme points, distinguishing effects and measured probabilities. -/
theorem represents_of_chart [Nontrivial X]
    (approx : OperationalProperties.Approximation O) (attain : OperationalProperties.Attainment O) (K : X ≃ᵃ[ℝ] E)
    (ball : K '' S = closedBall 0 1)
    (prob : ∀ f : X →ᵃ[ℝ] ℝ, (∀ x ∈ S, 0 ≤ f x ∧ f x ≤ 1) →
      ∀ n ∈ S, ∀ s ∈ S, f n = 1 → f s = 0 → ∀ x, f x = (1 + ⟪K n, K x⟫) / 2) :
    BitBall.Represents O (K.toAffineMap.comp (R).toAffineMap) := by
  have states : BijOn R (O).states S ∧ R '' (O).states.extremePoints ℝ = S.extremePoints ℝ :=
    ProbabilityChart.chart_states (L.tests 2).weight C cal
  obtain ⟨bijection,pure⟩ := states
  have pull (e) (he : e ∈ (O).effects) : ∃ f : X →ᵃ[ℝ] ℝ,
      (∀ u ∈ S, 0 ≤ f u ∧ f u ≤ 1) ∧ ∀ x ∈ (O).states, f (R x) = e x := by
    obtain ⟨f,hf⟩ := test_function D C hi cal e
    refine ⟨f,fun u hu => ?_,hf⟩
    obtain ⟨x,hx,rfl⟩ := bijection.surjOn hu
    rw [hf x hx]
    exact (O).valid e he hx
  constructor
  · exact (show BijOn K S (closedBall 0 1) by
      rw [← ball]
      exact K.injective.injOn.bijOn_image).comp bijection
  · let _ : Nontrivial E := K.injective.nontrivial
    change (fun x => K (R x)) '' (O).states.extremePoints ℝ = _
    rw [← image_image,pure,BitBall.pure_image,ball,StrictConvexSpace.extremePoints_closedBall_eq_sphere]
  · intro x hx y hy
    have mem := (image_eq_closedBall_iff K S).mp ball
    refine Iff.trans ?_ (Ball.distinguishable_iff (K (R x)) (K (R y))
      ((mem _).mp (bijection.mapsTo hx)) ((mem _).mp (bijection.mapsTo hy)))
    constructor
    · rintro ⟨e,he,yes,no⟩
      obtain ⟨f,hf,eq⟩ := pull e he
      obtain ⟨a,w,valid,h⟩ := measurement_in_chart K S ball f hf
      exact ⟨a,w,valid,(h _).symm.trans ((eq x hx).trans yes),
        (h _).symm.trans ((eq y hy).trans no)⟩
    · rintro ⟨a,w,valid,yes,no⟩
      obtain ⟨f,hf,eq⟩ := measurement_of_chart K S ball a w valid
      have read (z) (hz : z ∈ (O).states) : homog C f z = f (R z) :=
        homog_unit C f (Prod.ext (cal z hz) rfl)
      obtain ⟨g,hg,zero,one⟩ := approx.distinguish attain (valid_rule T L C D cal f hf)
        hy hx ((read y hy).trans ((eq _).trans no)) ((read x hx).trans ((eq _).trans yes))
      exact ⟨g,hg,one,zero⟩
  · intro e he x hx y hy yes no z hz
    obtain ⟨f,hf,eq⟩ := pull e he
    exact (eq z hz).symm.trans (prob f hf _ (bijection.mapsTo hx) _ (bijection.mapsTo hy)
      ((eq x hx).trans yes) ((eq y hy).trans no) _)
end

/-- Every polar probability law in a ball representation is realized by
one effect, uniformly over all the states of the model. -/
theorem Represents.pole {d : ℕ} {K : V →ᵃ[ℝ] EuclideanSpace ℝ (Fin d)}
    (h : Represents O K) (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) :
    ∃ e ∈ O.effects, ∀ z ∈ O.states, e z = (1 + ⟪u, K z⟫) / 2 := by
  obtain ⟨x,hx,px⟩ := h.states.surjOn (show u ∈ closedBall 0 1 by
    simp [mem_closedBall, hu])
  obtain ⟨y,hy,py⟩ := h.states.surjOn (show -u ∈ closedBall 0 1 by
    simp [mem_closedBall, hu])
  obtain ⟨e,he,one,zero⟩ := (h.opposite x hx y hy).mpr (by rw [px]; exact ⟨py,hu⟩)
  refine ⟨e,he,?_⟩
  rw [← px]
  exact h.probability e he x hx y hy one zero
end BitBall
end
end Theory
