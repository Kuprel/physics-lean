import FromAxioms.WeightedReachability

/-!
# Reachability with the laboratory's own reversible controls

Take all available changes having an available inverse. Their operator
image is precisely the space on which A11 supplies paths. Every
identification below is on preparations, without an assumption that
arbitrary affine automorphisms can be performed in the laboratory.
-/
namespace FromAxioms.PhysicalReachability
noncomputable section
open Set ModelOperations SourceNode AffineControlCharts

variable {V W I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (O : Operations V)

/-- Units of the available-change monoid are exactly the reversible devices. -/
def operators : O.changesˣ →* (V →L[ℝ] V) where
  toFun g := LinearMap.toContinuousLinearMap (g.val.val : V →ₗ[ℝ] V)
  map_one' := ContinuousLinearMap.ext fun _ => rfl
  map_mul' _ _ := ContinuousLinearMap.ext fun _ => rfl

theorem faithful : Function.Injective (operators O) := by
  intro g h e
  exact Units.val_injective (Subtype.ext (LinearMap.ext fun x =>
    DFunLike.congr_fun e x))

theorem available (g : O.changesˣ) : (operators O g).toLinearMap ∈ O.changes :=
  g.val.property

theorem exact_image (f : V →L[ℝ] V) :
    f ∈ range (operators O) ↔ f.toLinearMap ∈ O.changes ∧
      ∃ b ∈ O.changes, f.toLinearMap * b = 1 ∧ b * f.toLinearMap = 1 := by
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨available O g,g.inv.val,g.inv.property,congrArg Subtype.val g.val_inv,
      congrArg Subtype.val g.inv_val⟩
  · rintro ⟨hf,b,hb,e,d⟩
    exact ⟨⟨⟨_,hf⟩,⟨_,hb⟩,Subtype.ext e,Subtype.ext d⟩,ContinuousLinearMap.ext fun _ => rfl⟩

variable (a : V →ᵃ[ℝ] W) (mix : A1 O) (sep : InjOn a O.states)
    (hi : (interior (a '' O.states)).Nonempty)

/-- A reduced affine model needs no additional path or orbit data. -/
def model (mix : A1 O) (sep : InjOn a O.states) (hi : (interior (a '' O.states)).Nonempty) :
    Chart O (operators O) (a '' O.states) where
  read := a
  mix := mix
  separate := sep
  image := rfl
  reduced := (Convex.affine_image a mix).interior_nonempty_iff_affineSpan_eq_top.mp hi
  allowed := available O

/-- The state-span convention holds for the project's weighted systems
by WeightedReachability.spans. A11 is applied to the physical states,
before changing coordinates. -/
theorem given_pure_state_reachability (span : Submodule.span ℝ O.states = ⊤)
    (label : V → I) (a11 : A11 (operators O) O.states label) :
    let C := model O a mix sep hi
    BijOn a (O.states.extremePoints ℝ) ((a '' O.states).extremePoints ℝ) ∧
    (∀ u v : range (operators O), ∀ p : Path (C.realize u) (C.realize v),
      (∀ t, p t ∈ range C.realize) → ∃! q : Path u v, ∀ t, C.realize (q t) = p t) ∧
    C.SectorTransitive label :=
  (model O a mix sep hi).given_pure_state_reachability span label a11

end
end FromAxioms.PhysicalReachability
