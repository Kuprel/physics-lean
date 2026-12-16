import FromAxioms.ObservableControls

/-!
# Prescribed labels and reachable representatives

Only the weaker sectorwise rule is preserved by arbitrary refinements.
A11 requires one label on the pure states. Reachable representatives
depend separately on the topology of the control presentation.
-/
namespace FromAxioms.ControlAssumptions
noncomputable section
open Set SourceNode

variable {V G I J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Group G] (ρ : G →* (V →L[ℝ] V)) {S : Set V}

/-- The single-sector condition for the specified label. -/
def Single (S : Set V) (label : V → I) : Prop :=
  ∀ x ∈ S.extremePoints ℝ, ∀ y ∈ S.extremePoints ℝ, label x = label y

/-- The precise strengthening of the former rule. -/
theorem common_iff (label : V → I) :
    A11 ρ S label ↔ Single S label ∧ Sectorwise ρ S label :=
  ⟨fun h => ⟨h.common,h.sectorwise⟩, fun ⟨one,move⟩ x hx y hy =>
    ⟨one x hx y hy,move x hx y hy (one x hx y hy)⟩⟩

theorem refine_labels (label : V → I) (more : V → J) (h : Sectorwise ρ S label) :
    Sectorwise ρ S (fun x => (label x, more x)) :=
  fun x hx y hy e => h x hx y hy (congrArg Prod.fst e)

/-- This holds for *any* device group, including a transitive one.
No preparation, test, register operation or face has to be changed. -/
theorem forced_iff :
    (∀ label : V → V, Sectorwise ρ S label → Single S label) ↔
      (S.extremePoints ℝ).Subsingleton := by
  constructor
  · intro h x hx y hy
    exact h id (fun _ _ _ _ e => ⟨_,Joined.refl _,e⟩) x hx y hy
  · intro h label _ x hx y hy
    exact congrArg label (h hx hy)

theorem separated (h : ¬ (S.extremePoints ℝ).Subsingleton) :
    Sectorwise ρ S id ∧ ¬ Single S id :=
  ⟨fun _ _ _ _ e => ⟨_,Joined.refl _,e⟩,fun one => h fun _ hx _ hy => one _ hx _ hy⟩

/-- A sufficient criterion independent of the control dynamics. -/
theorem one_sector [TopologicalSpace I] [TotallyDisconnectedSpace I] (label : V → I)
    (pure : IsPreconnected (S.extremePoints ℝ))
    (continuous : ContinuousOn label (S.extremePoints ℝ)) : Single S label :=
  fun _ hx _ hy => (pure.image label continuous).subsingleton
    (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

section Lifting
variable [TopologicalSpace G]

/-- Only the endpoint has to have a reachable representative. -/
def Lifts (ρ : G →* (V →L[ℝ] V)) : Prop :=
  ∀ u : range ρ, Joined (⟨1,1,map_one ρ⟩ : range ρ) u →
    ∃ g, Joined (1:G) g ∧ ρ g = u.val

/-- This also covers compact controls with a nontrivial kernel.
The image of the identity path component is clopen in the operator
image. An operator path starting at the identity stays in that set. -/
theorem lift_of_local_paths [CompactSpace G] [IsTopologicalGroup G]
    [LocallyPathConnectedSpace G] (cont : Continuous ρ) : Lifts ρ := by
  let f : G → range ρ := fun g => ⟨ρ g,mem_range_self g⟩
  have closed : IsClosedMap f := (cont.subtype_mk _).isClosedMap
  have onto : Function.Surjective f := by
    rintro ⟨_,g,rfl⟩
    exact ⟨g,rfl⟩
  let B := f '' pathComponent (1:G)
  have sat : IsOpen (f ⁻¹' B) := by
    refine isOpen_iff_forall_mem_open.mpr ?_
    rintro g ⟨h,hh,eq⟩
    refine ⟨pathComponent g,?_,IsOpen.pathComponent _,Joined.refl g⟩
    intro k hk
    refine ⟨h * (g⁻¹ * k),?_,Subtype.ext ?_⟩
    · have step := (Joined.refl g⁻¹).mul (show Joined g k from hk)
      rw [inv_mul_cancel] at step
      change Joined 1 (h * (g⁻¹ * k))
      simpa only [one_mul] using (show Joined 1 h from hh).mul step
    · change ρ (h * (g⁻¹ * k)) = ρ k
      have e : ρ h = ρ g := congrArg Subtype.val eq
      rw [map_mul,e,← map_mul,mul_inv_cancel_left]
  have cl : IsClopen B := by
    refine ⟨closed _ (IsClosed.pathComponent _),isClosed_compl_iff.mp ?_⟩
    rw [← image_preimage_eq Bᶜ onto]
    exact closed _ sat.isClosed_compl
  rintro u ⟨p⟩
  have start : (range p ∩ B).Nonempty :=
    ⟨_,⟨0,p.source⟩,1,Joined.refl _,Subtype.ext (map_one ρ)⟩
  obtain ⟨g,hg,e⟩ := (isPreconnected_range p.continuous).subset_isClopen cl start
    (show u ∈ range p from ⟨1,p.target⟩)
  exact ⟨g,hg,congrArg Subtype.val e⟩

end Lifting

section Reduced
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] (σ : G →* (W →L[ℝ] W))

/-- Compact faithful presentations need no local path hypothesis. -/
theorem faithful [TopologicalSpace G] [CompactSpace G]
    (cont : ∀ x, Continuous fun g => σ g x) (faith : Function.Injective σ) :
    Lifts σ := by
  intro u hu
  let e := ObservableControls.devices σ cont faith
  have h1 : e 1 = ⟨1,1,map_one σ⟩ := Subtype.ext (map_one σ)
  have joined := hu.map e.symm.continuous
  rw [← h1,e.symm_apply_apply] at joined
  exact ⟨e.symm u,joined,congrArg Subtype.val (e.apply_symm_apply u)⟩

open ObservableControls in
/-- In the observable presentation this is unconditional. The
identification uses the original image, so it also preserves A10. -/
theorem reduced {K : Set W} (stable : ∀ g, σ g '' K = K) :
    Lifts (action σ stable) := by
  intro u hu
  let change : range (action σ stable) → range σ := fun v =>
    ⟨v.val,(same_actions σ stable).subset v.property⟩
  have hc : Continuous change := continuous_subtype_val.subtype_mk _
  have path := (hu.map hc).map (identification σ stable).continuous
  refine ⟨embed σ stable (change u),?_,apply_embed σ stable (change u)⟩
  exact (embed_one σ stable) ▸ path

end Reduced
end
end FromAxioms.ControlAssumptions
