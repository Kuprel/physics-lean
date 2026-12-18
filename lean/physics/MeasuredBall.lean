import math.OperationalOdds
import physics.FiniteSources
import physics.SectorContinuity

namespace Theory
noncomputable section
open Set Metric StateCount Symmetries Reconstruction Axioms
open scoped RealInnerProductSpace

namespace Reconstruction.Measurements
variable {F : ℕ → System} (m : Measurements F)

/-- The point of the measured span assigned to a normalized preparation. -/
def point (x : (observed m.D 2).states) : m.Space :=
  (m.reduction.chart.coords x.val).2

/-- Undo the choice of origin and express the result as the BitCoordinates readings. -/
def readings : m.Space →ᵃ[ℝ] PreparationRules.State (Fin m.n) :=
  (BitGeometry.euclidean m.n).symm.toLinearMap.toAffineMap.comp m.reduction.decode

theorem readings_point (x : (observed m.D 2).states) :
    m.readings (m.point x) = StateFromTests.coords m.E m.tests x := by
  change (BitGeometry.euclidean m.n).symm
    (m.reduction.decode (m.reduction.chart.coords x.val).2) = _
  rw [m.reduction.measured]
  exact (BitGeometry.euclidean m.n).symm_apply_apply _

theorem readings_injective : Function.Injective m.readings :=
  (BitGeometry.euclidean m.n).symm.injective.comp m.reduction.faithful

theorem point_injective : Function.Injective m.point := by
  intro x y eq
  apply m.a4.1
  rw [← m.readings_point, ← m.readings_point, eq]

theorem point_range : range m.point = m.reduction.states := by
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨w,hw,eq⟩ := m.reduction.image.subset ⟨x.val,x.property,rfl⟩
    exact (show w = m.point x from congrArg Prod.snd eq) ▸ hw
  · intro hv
    obtain ⟨x,hx,eq⟩ := m.reduction.image.symm.subset ⟨v,hv,rfl⟩
    exact ⟨⟨x,hx⟩,congrArg Prod.snd eq⟩

/-- The reduction already gives compactness, including for redundant lists. -/
theorem compact_span : IsCompact m.reduction.states := m.reduction.shape.1

theorem finite_shape : FiniteShape m.reduction.states := m.reduction.shape

/-- The linear reading map is faithful on the laboratory states and
identifies exactly their extreme points. -/
theorem original_states :
    let read := WeightedReachability.read m.reduction.chart
    let states := (observed m.D 2).states
    BijOn read states m.reduction.states ∧
      read '' states.extremePoints ℝ = m.reduction.states.extremePoints ℝ :=
  ProbabilityChart.chart_states (m.L.tests 2).weight m.reduction.chart m.calibrated

theorem span_nontrivial : Nontrivial m.Space := by
  let _ := m.a4.2
  exact m.point_injective.nontrivial

/-- The normalized slice of the weighted chart already mixes linearly. -/
theorem convex_span : Convex ℝ m.reduction.states := chart_mix m.reduction.chart

theorem mixtures :
    ∀ a ∈ m.readings '' m.reduction.states, ∀ b ∈ m.readings '' m.reduction.states,
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        PreparationRules.forgotten t a b ∈ m.readings '' m.reduction.states := by
  intro a ha b hb t ht hle
  rw [PreparationRules.forgotten_eq_combo]
  exact m.convex_span.affine_image m.readings ha hb ht (sub_nonneg.mpr hle)
    (by ring)

variable {G : Type*} [Group G] (ρ : G →* (m.Space →L[ℝ] m.Space))
  (bit : ∀ g, PairTables.liftChange m.reduction.chart m.reduction.shape.2 ρ g ∈
    (observed m.D 2).changes)
  (a11 : PureTransport ρ m.reduction.states)

include bit in
theorem preserves (g : G) : ρ g '' m.reduction.states = m.reduction.states :=
  ObservableReconstruction.invariant ρ
    (stable_of_lifts _ _ _ m.reduction.image ρ bit) g

include bit a11 in
theorem transitive : AffineBit.SmoothlyTransitive m.reduction.states :=
  (ObservableControls.reconstruction ρ
    (m.preserves ρ bit) a11).1

open AffineBit PartOnePremises

local notation "S₀" => m.reduction.states

/-- Every affine symmetry fixes a shared center and preserves one
positive definite form on differences of measured states. -/
theorem rotations :
    ∃ c ∈ S₀, (∀ g : Symmetry S₀, ∀ x, linearPart S₀ g (x - c) = g.val x - c) ∧
      ∃ B : m.Space →ₗ[ℝ] m.Space →ₗ[ℝ] ℝ,
        (∀ u v, B u v = B v u) ∧ (∀ v, v ≠ 0 → 0 < B v v) ∧
        ∀ g : Symmetry S₀, ∀ u v, B (linearPart S₀ g u) (linearPart S₀ g v) = B u v :=
  invariant_geometry m.convex_span m.finite_shape

include bit a11 in
/-- All pure points have the same radius, before imposing BitCompleteness. -/
theorem pure_sphere :
    ∃ (B : m.Space →ₗ[ℝ] m.Space →ₗ[ℝ] ℝ) (c : m.Space), c ∈ S₀ ∧
      (∀ v, v ≠ 0 → 0 < B v v) ∧
      ∀ s ∈ (S₀).extremePoints ℝ, ∀ t ∈ (S₀).extremePoints ℝ,
        B (s - c) (s - c) = B (t - c) (t - c) :=
  one_sphere_of_transitive m.finite_shape m.convex_span
    (m.transitive ρ bit a11).endpoints

include bit a11 in
theorem connected : IsPreconnected ((S₀).extremePoints ℝ) :=
  SectorContinuity.connected_of_transport ρ m.convex_span (m.preserves ρ bit) a11

include bit a11 in
/-- A continuous reading cannot give precisely the two classical pure
values on the pure preparations. The intermediate value is forced by
PureTransport even before the discrimination and face rules are invoked. -/
theorem no_classical_bit (f : m.Space → ℝ) (cont : Continuous f) :
    f '' (S₀).extremePoints ℝ ≠ (Icc (0 : ℝ) 1).extremePoints ℝ := by
  rw [Reversible.classical_bit_pure_states]
  exact SectorReadings.no_two_values (m.connected ρ bit a11) f cont.continuousOn zero_lt_one

local notation "d₀" => Module.finrank ℝ m.Space

include bit a11 in
/-- Connected pure preparations already exclude an interval, before the
ball, effect approximation and subspace axioms enter. -/
theorem not_a_segment : 2 ≤ d₀ := by
  let _ := m.span_nontrivial
  exact SectorReadings.two_le_of_connected m.finite_shape m.convex_span (m.connected ρ bit a11)

variable (a6 : BitCompleteness (observed m.D 2)) (omitFaces : BinarySubspaces.ZeroFaces (observed m.D))
include bit a11 a6 omitFaces

/-- Perfect pair discrimination excludes flat exposed faces. This step
uses no assumption that the whole test set is closed. -/
theorem round :
    ∃ c r T, Round S₀ c r T :=
  round_of_transitive m.compact_span m.reduction.shape.2 m.convex_span
    (m.transitive ρ bit a11).endpoints
    (BinaryDiscrimination.sure_yes m.D m.reduction.chart a6 m.calibrated omitFaces)

/-- Normalize the radius once for all affine tests. -/
theorem ball_probabilities :
    ∃ K : m.Space ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d₀),
      K '' S₀ = closedBall 0 1 ∧
      ∀ f : m.Space →ᵃ[ℝ] ℝ, (∀ x ∈ S₀, 0 ≤ f x ∧ f x ≤ 1) →
      ∀ n ∈ S₀, ∀ s ∈ S₀, f n = 1 → f s = 0 → ∀ x, f x = (1 + ⟪K n, K x⟫) / 2 := by
  obtain ⟨_,_,_,h⟩ := m.round ρ bit a11 a6 omitFaces
  exact OperationalOdds.probabilities_of_round h

/-- A continuous path of orthogonal matrices reverses the chosen pole. -/
theorem pole_flip :
    ∃ R : ℝ → Matrix (Fin d₀) (Fin d₀) ℝ,
      (∀ t, (R t).transpose * R t = 1) ∧
      (∀ i j, Continuous fun t => R t i j) ∧ R 0 = 1 ∧
      (R 1).mulVec (ThreeDimensions.axis d₀) = -ThreeDimensions.axis d₀ := by
  let _ := m.span_nontrivial
  obtain ⟨_,_,_,h⟩ := m.round ρ bit a11 a6 omitFaces
  exact h.smooth_flip (m.transitive ρ bit a11)

end Reconstruction.Measurements
end
end Theory
