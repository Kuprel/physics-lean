import FromAxioms.FiniteSources
import FromAxioms.OperationalOdds
import FromAxioms.SectorContinuity

/-!
# A ball in the span of the measured bit probabilities

The separating coordinates below are the original A7 tests, with any
redundancy removed by the measured reduction. The argument uses perfect
discrimination for a pair of preparations. It never completes the test
catalogue by taking limits. In particular it precedes both the count of
dimensions and the reconstruction of quantum registers.
-/

namespace FromAxioms
noncomputable section
open Set Metric StateCount Symmetries Reconstruction SourceNode
open scoped RealInnerProductSpace

namespace Reconstruction.Measurements
variable {F : ℕ → System} (m : Measurements F)

/-- The point of the measured span assigned to a normalized preparation. -/
def point (x : (observed m.D 2).states) : m.Space :=
  (m.reduction.chart.coords x.val).2

/-- Undo the choice of origin and express the result as the A7 readings. -/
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
  apply m.a7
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

/-- Recover compactness from the actual finite readings (A8). A linear
left inverse on differences undoes even a redundant list of tests. -/
theorem compact_span : IsCompact m.reduction.states := by
  obtain ⟨L,hL⟩ := m.readings.linear.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (m.readings.linear_injective_iff.mpr m.readings_injective))
  let undo := fun y => L (y - m.readings 0)
  have undo_read (x : m.Space) : undo (m.readings x) = x := by
    change L (m.readings x -ᵥ m.readings 0) = x
    rw [← m.readings.linearMap_vsub, ← LinearMap.comp_apply, hL]
    simp
  have recovers : undo ∘ StateFromTests.coords m.E m.tests = m.point := by
    funext x
    rw [Function.comp_apply, ← m.readings_point, undo_read]
  rw [← m.point_range, ← recovers, range_comp]
  exact (BitGeometry.compact m.E m.tests m.a8).image
    (L.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))

theorem finite_shape : FiniteShape m.reduction.states :=
  ⟨m.compact_span,m.reduction.shape.2⟩

/-- The linear reading map is faithful on the laboratory states and
identifies exactly their extreme points. -/
theorem original_states :
    let read := WeightedReachability.read m.reduction.chart
    let states := (observed m.D 2).states
    BijOn read states m.reduction.states ∧
      read '' states.extremePoints ℝ = m.reduction.states.extremePoints ℝ := by
  have eq : (observed m.D 2).states =
      Apart.base (WeightedReachability.weight m.reduction.chart) := by
    ext x
    change (x ∈ (F 2).cone ∧ (m.L.tests 2).total x = 1) ↔
      (x ∈ (F 2).cone ∧ (WeightedReachability.weight m.reduction.chart).total x = 1)
    rw [m.reduction.weight]
  dsimp only
  rw [eq]
  have onto := WeightedReachability.normalized m.reduction.chart
  refine ⟨⟨mapsTo_iff_image_subset.mpr onto.subset,
    WeightedReachability.separates _,onto.symm.subset⟩,?_⟩
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (WeightedReachability.pure _ hx.1).mp hx
  · intro hy
    obtain ⟨x,hx,rfl⟩ := onto.symm.subset hy.1
    exact ⟨x,(WeightedReachability.pure _ hx).mpr hy,rfl⟩

theorem span_nontrivial : Nontrivial m.Space := by
  let _ := m.distinct
  exact m.point_injective.nontrivial

/-- A1 passes to the actual chart and to its finite vector of readings. -/
theorem convex_span (a1 : A1 (observed m.D 2)) : Convex ℝ m.reduction.states := by
  rw [← m.point_range]
  let p := (LinearMap.snd ℝ ℝ m.Space).comp m.reduction.chart.coords
  have image : range m.point = p '' (observed m.D 2).states := by
    ext v
    exact ⟨fun ⟨x,h⟩ => ⟨x.val,x.property,h⟩,fun ⟨x,hx,h⟩ => ⟨⟨x,hx⟩,h⟩⟩
  rw [image]
  exact Convex.linear_image a1 p

theorem mixtures (a1 : A1 (observed m.D 2)) :
    ∀ a ∈ m.readings '' m.reduction.states, ∀ b ∈ m.readings '' m.reduction.states,
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        PreparationRules.forgotten t a b ∈ m.readings '' m.reduction.states := by
  intro a ha b hb t ht hle
  rw [PreparationRules.forgotten_eq_combo]
  exact (m.convex_span a1).affine_image m.readings ha hb ht (sub_nonneg.mpr hle)
    (by ring)

variable {G I : Type*} [Group G] (ρ : G →* (m.Space →L[ℝ] m.Space))
  (a10 : A10.actual m ρ) (label : m.Space → I)
  (a11 : A11 ρ m.reduction.states label)

include a10 a11 in
theorem transitive : AffineBit.SmoothlyTransitive m.reduction.states :=
  (ObservableControls.reconstruction ρ
    (ObservableReconstruction.invariant ρ (FiniteControls.stable m ρ a10)) label a11).1

open AffineBit PartOnePremises

local notation "S₀" => m.reduction.states
variable (a1 : A1 (observed m.D 2))

include a1 in
/-- Every affine symmetry fixes a shared center and preserves one
positive definite form on differences of measured states. -/
theorem rotations :
    ∃ c ∈ S₀, (∀ g : Symmetry S₀, ∀ x, linearPart S₀ g (x - c) = g.val x - c) ∧
      ∃ B : m.Space →ₗ[ℝ] m.Space →ₗ[ℝ] ℝ,
        (∀ u v, B u v = B v u) ∧ (∀ v, v ≠ 0 → 0 < B v v) ∧
        ∀ g : Symmetry S₀, ∀ u v, B (linearPart S₀ g u) (linearPart S₀ g v) = B u v :=
  rotations_of_preparations m.readings m.readings_injective (m.mixtures a1) m.finite_shape

include a1 a10 a11 in
/-- All pure points have the same radius, before imposing A12. -/
theorem pure_sphere :
    ∃ (B : m.Space →ₗ[ℝ] m.Space →ₗ[ℝ] ℝ) (c : m.Space), c ∈ S₀ ∧
      (∀ v, v ≠ 0 → 0 < B v v) ∧
      ∀ s ∈ (S₀).extremePoints ℝ, ∀ t ∈ (S₀).extremePoints ℝ,
        B (s - c) (s - c) = B (t - c) (t - c) :=
  one_sphere_of_pure_paths m.finite_shape (m.convex_span a1)
    (m.transitive ρ a10 label a11)

include a1 a10 a11 in
/-- A continuous reading cannot give precisely the two classical pure
values on the pure preparations. The intermediate value is forced by
A11 even before the discrimination and face rules are invoked. -/
theorem no_classical_bit (f : m.Space → ℝ) (cont : Continuous f) :
    f '' (S₀).extremePoints ℝ ≠ (Icc (0 : ℝ) 1).extremePoints ℝ := by
  intro eq
  have h := (SectorContinuity.connected_of_a11 ρ (m.convex_span a1)
    (ObservableReconstruction.invariant ρ (FiniteControls.stable m ρ a10))
    label a11).image f cont.continuousOn
  rw [eq, Reversible.classical_bit_pure_states] at h
  have mid := h.Icc_subset (a := (0 : ℝ)) (b := 1) (by simp) (by simp)
    (show (1/2 : ℝ) ∈ Icc 0 1 by norm_num)
  norm_num at mid

variable (a12 : A12 (observed m.D 2)) (omitFaces : TestExtension.Subspaces (observed m.D))
include a1 a10 a11 a12 omitFaces

/-- Perfect pair discrimination excludes flat exposed faces. This step
uses no assumption that the whole test set is closed. -/
theorem round :
    ∃ c r T, Round S₀ c r T :=
  affine_ball m.readings m.readings_injective (m.mixtures a1)
    m.compact_span m.reduction.shape.2 (m.transitive ρ a10 label a11)
    (BinaryDiscrimination.sure_yes m.D m.reduction.chart a12 m.calibrated omitFaces)

local notation "d₀" => Module.finrank ℝ m.Space

/-- Normalize the radius once for all affine tests. The set supplied by
`sureYesIsUnique_iff_split` consists of mathematical probability rules.
Uniqueness follows from the existence of one discriminator per pair. -/
theorem ball_probabilities :
    ∃ K : m.Space ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d₀),
      K '' S₀ = closedBall 0 1 ∧
      ∀ f : m.Space →ᵃ[ℝ] ℝ, (∀ x ∈ S₀, 0 ≤ f x ∧ f x ≤ 1) →
      ∀ n ∈ S₀, ∀ s ∈ S₀, f n = 1 → f s = 0 → ∀ x, f x = (1 + ⟪K n, K x⟫) / 2 := by
  obtain ⟨_,rules,unique⟩ := sureYesIsUnique_iff_split.mp
    (BinaryDiscrimination.sure_yes m.D m.reduction.chart a12 m.calibrated omitFaces)
  exact OperationalOdds.probabilities m.readings m.readings_injective (m.mixtures a1)
    m.finite_shape (m.transitive ρ a10 label a11) rules unique

/-- A continuous path of orthogonal matrices reverses the chosen pole. -/
theorem pole_flip :
    ∃ R : ℝ → Matrix (Fin d₀) (Fin d₀) ℝ,
      (∀ t, (R t).transpose * R t = 1) ∧
      (∀ i j, Continuous fun t => R t i j) ∧ R 0 = 1 ∧
      (R 1).mulVec (ThreeDimensions.axis d₀) = -ThreeDimensions.axis d₀ := by
  let _ := m.span_nontrivial
  obtain ⟨_,_,_,h⟩ := m.round ρ a10 label a11 a1 a12 omitFaces
  exact h.smooth_flip (m.transitive ρ a10 label a11)

/-- A nontrivial measured bit cannot have a one-dimensional span. -/
theorem not_a_segment : 2 ≤ d₀ := by
  let _ := m.span_nontrivial
  obtain ⟨R,orth,cont,start,finish⟩ := m.pole_flip ρ a10 label a11 a1 a12 omitFaces
  exact ThreeDimensions.two_le_of_smooth_flip Module.finrank_pos R orth cont start finish

end Reconstruction.Measurements
end
end FromAxioms
