import math.OperationalProperties

/-!
# Finite bit geometry from the operational tests

Use A1 on the full probability tables of the very same bit as A7 and
A8. The test projection preserves mixtures. Only the affine span of
the projected states has to contain a ball. Repeated tests and constant
coordinates can make the ambient interior empty.
-/
namespace Theory.BitGeometry
noncomputable section
open StateFromTests ModelOperations Symmetries Set

variable {S B J T U : Type*} (E : Experiment S B J T U)
  {n : ℕ} (tests : Fin n → U)

/-- The preparation and test part of the bit experiment. The identity
suffices here because A1 refers only to the state set. -/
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
end
end Theory.BitGeometry
