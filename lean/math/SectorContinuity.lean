import math.SectorReadings

/-!
# Continuity of sector labels

Continuity of discrete labels on all mixtures is very restrictive.
A single orbit connected by paths gives a connected pure
boundary with a constant label. The local resolution and bit geometry arguments also
apply to the weaker sectorwise condition.
-/
namespace Theory.SectorContinuity
noncomputable section
open Set OperationalProperties Symmetries StateFromTests SectorReadings

variable {I : Type*} [TopologicalSpace I]

theorem constant_iff {X : Type*} [TopologicalSpace X] [TotallyDisconnectedSpace I]
    {K : Set X} (connected : IsPreconnected K) (label : X → I) :
    ContinuousOn label K ↔ ∀ x ∈ K, ∀ y ∈ K, label x = label y := by
  constructor
  · exact fun h _ hx _ hy => (connected.image label h).subsingleton
      (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  · intro h
    rcases K.eq_empty_or_nonempty with rfl | ⟨y,hy⟩
    · simp
    · exact continuousOn_const.congr (fun x hx => h x hx y hy)

variable {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {S : Set V}

/-- Local constancy from a local probability gap. Test choice may depend on
both preparations. No connectedness or regularity of the labels is used. -/
theorem pure (label : V → I) (inside : (interior S).Nonempty)
    (gap : Resolved S label) : ContinuousOn label (S.extremePoints ℝ) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply IsLocallyConstant.continuous
  intro s
  apply Metric.isOpen_iff.mpr
  intro x hx
  obtain ⟨ε,pos,bound⟩ := gap _ x.property
  obtain ⟨δ,hd,close⟩ := uniform inside pos
  refine ⟨δ,hd,?_⟩
  intro y hy
  have eq : label y = label x := by
    by_contra ne
    obtain ⟨f,hf,h⟩ := bound _ y.property ne
    exact (close x y hy f hf).not_ge h
  change label y ∈ s
  rw [eq]
  exact hx

variable [Group G] (ρ : G →* (V →L[ℝ] V))

omit [TopologicalSpace I] in
/-- The path of observed actions stays on the pure boundary. -/
theorem orbit (mix : Convex ℝ S) (stable : ∀ g, ρ g '' S = S)
    {x y : V} (hx : x ∈ S.extremePoints ℝ) (hy : y ∈ S.extremePoints ℝ)
    (label : V → I) (moveInSector : Sectorwise ρ S label) (eq : label x = label y) :
    ∃ K ⊆ S.extremePoints ℝ, x ∈ K ∧ y ∈ K ∧ IsPreconnected K := by
  obtain ⟨u,⟨p⟩,move⟩ := moveInSector x hx y hy eq
  let f : unitInterval → V := fun t => (p t).val x
  have cont : Continuous f :=
    (continuous_subtype_val.comp p.continuous).clm_apply continuous_const
  refine ⟨range f,?_,⟨0,by simp [f,p.source]⟩,⟨1,by simp [f,p.target,move]⟩,
    isPreconnected_range cont⟩
  rintro _ ⟨t,rfl⟩
  let a := (PureReachability.equiv ρ (p t)).toAffineEquiv
  have image : a.toAffineMap '' S = S := (PureReachability.realize ρ stable (p t)).property
  have h := (PureReachability.pure_iff a.toAffineMap mix a.injective.injOn hx.1).mp hx
  rw [image] at h
  exact h

omit [TopologicalSpace I] in
/-- If the chart has at most one dimension the two specified
points exhaust the pure states. Otherwise the full boundary is connected. -/
theorem boundary [FiniteDimensional ℝ V] (shape : FiniteShape S) (mix : Convex ℝ S)
    (yes : BitAxioms.SureYesIsUnique S) (stable : ∀ g, ρ g '' S = S)
    (label : V → I) (moveInSector : Sectorwise ρ S label)
    {x y : V} (hx : x ∈ S.extremePoints ℝ) (hy : y ∈ S.extremePoints ℝ)
    (ne : x ≠ y) (same : label x = label y) : IsPreconnected (S.extremePoints ℝ) := by
  rcases lt_or_ge 1 (Module.finrank ℝ V) with dim | dim
  · exact connected shape mix yes dim
  obtain ⟨K,sub,xk,yk,hK⟩ := orbit ρ mix stable hx hy label moveInSector same
  have back : S.extremePoints ℝ ⊆ K := by
    intro z hz
    rcases line shape mix dim hx hy ne z hz with rfl | rfl
    · exact xk
    · exact yk
  rwa [← sub.antisymm back]

/-- An injective labelling satisfies the weaker sectorwise rule and can fail to be locally constant,
even on a connected pure boundary. -/
theorem obstruction [TotallyDisconnectedSpace I] (label : V → I)
    (inj : Function.Injective label) (conn : IsPreconnected (S.extremePoints ℝ))
    (many : ¬(S.extremePoints ℝ).Subsingleton) :
    Sectorwise ρ S label ∧ ¬ContinuousOn label (S.extremePoints ℝ) := by
  refine ⟨fun _ _ _ _ e => ⟨_,Joined.refl _,inj e⟩,fun cont => many ?_⟩
  exact fun _ hx _ hy => inj ((constant_iff conn label).mp cont _ hx _ hy)
end
end Theory.SectorContinuity
