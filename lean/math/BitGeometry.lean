import math.OperationalProperties

/-!
# Finite bit geometry from the operational tests

Take convex mixtures of the full probability tables of a bit. The test projection preserves mixtures. Only the affine span of
the projected states has to contain a ball. Repeated tests and constant
coordinates can make the ambient interior empty.
-/
namespace Theory.BitGeometry
noncomputable section
open StateFromTests ModelOperations Symmetries Set

variable {S B J T U : Type*} (E : Experiment S B J T U)
  {n : ℕ} (tests : Fin n → U)

/-- The preparation and test part of the bit experiment. The identity
suffices here because convexity concerns just the state set. -/
def tables : Operations (U → ℝ) where
  states := range E.bit
  effects := range (fun u : U => (LinearMap.proj u : Module.Dual ℝ (U → ℝ)))
  changes := ⊥
  onto := by
    intro f hf
    rw [Submonoid.mem_bot] at hf
    subst f
    exact image_id _
  valid := by
    rintro _ ⟨u,rfl⟩ _ ⟨b,rfl⟩
    exact E.probBit b u

def select : (U → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  LinearMap.pi (fun i => LinearMap.proj (tests i))

theorem projection :
    select tests '' (tables E).states = range (coords E tests) :=
  (Set.range_comp (select tests) E.bit).symm

/-- Put the origin at a preparation and use exactly the direction
space of the affine span. This is the full-dimensional hypothesis used
in the compact group argument in Symmetries. -/
theorem reduce {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {K : Set V} (hne : K.Nonempty)
    (hc : IsCompact K) (hv : Convex ℝ K) :
    ∃ (D : Submodule ℝ V) (a : D →ᵃ[ℝ] V), Function.Injective a ∧
      range a = (affineSpan ℝ K : Set V) ∧ a '' (a ⁻¹' K) = K ∧
      Convex ℝ (a ⁻¹' K) ∧ FiniteShape (a ⁻¹' K) := by
  let A := affineSpan ℝ K
  obtain ⟨p,hp⟩ := hne
  let o : A := ⟨p,subset_affineSpan _ _ hp⟩
  let _ : Nonempty A := ⟨o⟩
  let e := AffineIsometryEquiv.vaddConst ℝ o
  let a := A.subtype.comp e.toAffineEquiv.toAffineMap
  have iso : Isometry a := isometry_subtype_coe.comp e.isometry
  have ran : range a = (A : Set V) := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact (e y).property
    · intro hx
      obtain ⟨y,hy⟩ := e.surjective ⟨x,hx⟩
      exact ⟨y,congrArg Subtype.val hy⟩
  have img : a '' (a ⁻¹' K) = K :=
    image_preimage_eq_of_subset (by rw [ran]; exact subset_affineSpan _ _)
  refine ⟨A.direction,a,iso.injective,ran,img,hv.affine_preimage _,?_,?_⟩
  · rwa [iso.isEmbedding.isCompact_iff,img]
  · have hi := (show K.Nonempty from ⟨p,hp⟩).intrinsicInterior hv
    rw [intrinsicInterior,image_nonempty] at hi
    change (interior (e.toHomeomorph ⁻¹' ((↑) ⁻¹' K : Set A))).Nonempty
    rw [← Homeomorph.preimage_interior]
    exact hi.preimage e.surjective

/-- Euclidean coordinates permit all the inner product arguments used
later on the reduced subspace. -/
def euclidean (n : ℕ) : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm

def points := euclidean n ∘ coords E tests

/-- A finite probability image is compact exactly when it contains
its sequential limits. Boundedness follows from the coordinate ranges. -/
theorem compact_iff :
    IsCompact (range (coords E tests)) ↔ IsSeqClosed (range (coords E tests)) := by
  refine ⟨fun k => isSeqClosed_iff_isClosed.mpr k.isClosed,fun h8 => ?_⟩
  have sub : range (coords E tests) ⊆ Icc (0 : Fin n → ℝ) 1 := by
    rintro _ ⟨b,rfl⟩
    exact ⟨fun i => (E.probBit b (tests i)).1,fun i => (E.probBit b (tests i)).2⟩
  exact isCompact_Icc.of_isClosed_subset (isSeqClosed_iff_isClosed.mp h8) sub

/-- Characterize when a finite table admits a faithful compact convex
chart with interior in its actual affine span. No dimension or
minimality assumption on the list of tests is necessary. -/
theorem chart_iff :
    (Nonempty B ∧ Function.Injective (coords E tests) ∧ IsSeqClosed (range (coords E tests)) ∧
      Convex ℝ (range (coords E tests))) ↔
    Function.Injective (points E tests) ∧
    ∃ (D : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (a : D →ᵃ[ℝ] EuclideanSpace ℝ (Fin n)),
      Function.Injective a ∧ range a = (affineSpan ℝ (range (points E tests)) : Set _) ∧
      a '' (a ⁻¹' range (points E tests)) = range (points E tests) ∧
      Convex ℝ (a ⁻¹' range (points E tests)) ∧ FiniteShape (a ⁻¹' range (points E tests)) := by
  constructor
  · rintro ⟨ne,sep,closed,mix⟩
    refine ⟨(euclidean n).injective.comp sep,reduce (range_nonempty _) ?_ ?_⟩
    · rw [points,Set.range_comp]
      exact ((compact_iff E tests).mpr closed).image
        (euclidean n).continuous_of_finiteDimensional
    · rw [points,Set.range_comp]
      exact mix.linear_image (euclidean n).toLinearMap
  · rintro ⟨inj,D,a,_,_,onto,mix,compact,interior⟩
    have e : (euclidean n).symm '' range (points E tests) = range (coords E tests) := by
      rw [points,range_comp,image_image]
      simp only [LinearEquiv.symm_apply_apply,image_id']
    have ne : (range (points E tests)).Nonempty := by
      rw [← onto]
      exact (interior.mono interior_subset).image a
    have h := compact.image a.continuous_of_finiteDimensional
    rw [onto] at h
    have v := mix.affine_image a
    rw [onto] at v
    obtain ⟨_,b,_⟩ := ne
    refine ⟨⟨b⟩,fun x y eq => inj (congrArg (euclidean n) eq),(compact_iff E tests).mp ?_,?_⟩
    · rw [← e]
      exact h.image (euclidean n).symm.continuous_of_finiteDimensional
    · rw [← e]
      exact v.linear_image (euclidean n).symm.toLinearMap

end
end Theory.BitGeometry
