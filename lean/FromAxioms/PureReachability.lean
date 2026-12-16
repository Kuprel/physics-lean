import FromAxioms.BitGeometry

/-!
# Pure preparations and paths of realized controls

The topology in A11 is that of the operator image. This is the group
of distinguishable actions. The embedding in the affine symmetry group
preserves and reflects paths. Lifting to a particular device presentation
is a separate question.
-/
namespace FromAxioms.PureReachability
noncomputable section
open Set Symmetries SourceNode

section
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- The coordinates need only separate actual preparations. -/
theorem pure_iff (a : V →ᵃ[ℝ] W) {S : Set V} (hS : Convex ℝ S)
    (faithful : InjOn a S) {x : V} (hx : x ∈ S) :
    x ∈ S.extremePoints ℝ ↔ a x ∈ (a '' S).extremePoints ℝ := by
  constructor
  · intro h
    refine ⟨mem_image_of_mem _ hx, ?_⟩
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ e
    rw [← image_openSegment] at e
    obtain ⟨y,hy,ey⟩ := e
    have eq := faithful (hS.openSegment_subset hu hv hy) hx ey
    subst y
    exact congrArg a (h.2 hu hv hy)
  · intro h
    refine ⟨hx,?_⟩
    intro u hu v hv he
    apply faithful hu hx
    apply h.2 (mem_image_of_mem _ hu) (mem_image_of_mem _ hv)
    rw [← image_openSegment]
    exact mem_image_of_mem _ he

end

variable {V G I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Group G]
  (ρ : G →* (V →L[ℝ] V)) {S : Set V} (stable : ∀ g, ρ g '' S = S)

def equiv (u : range ρ) : V ≃ₗ[ℝ] V :=
  LinearEquiv.ofBijective u.val.toLinearMap (by
    obtain ⟨_,g,rfl⟩ := u
    have l : Function.LeftInverse (ρ g⁻¹) (ρ g) := by
      intro x
      change (ρ g⁻¹ * ρ g) x = x
      rw [← map_mul,inv_mul_cancel,map_one]
      rfl
    have r : Function.RightInverse (ρ g⁻¹) (ρ g) := by
      intro x
      change (ρ g * ρ g⁻¹) x = x
      rw [← map_mul,mul_inv_cancel,map_one]
      rfl
    exact ⟨l.injective,r.surjective⟩)

def realize (u : range ρ) : Symmetry S :=
  ⟨(equiv ρ u).toAffineEquiv,by
    obtain ⟨_,g,rfl⟩ := u
    exact stable g⟩

theorem realize_apply (u : range ρ) (x : V) :
    (realize ρ stable u).val x = u.val x := rfl

theorem realize_one :
    realize ρ stable ⟨1,1,map_one ρ⟩ = 1 := by
  apply Subtype.ext
  ext x
  rfl

variable [FiniteDimensional ℝ V]

theorem coords (u : range ρ) :
    chart (realize ρ stable u).val = (u.val,0) := by
  exact Prod.ext (ContinuousLinearMap.ext fun _ => rfl) (map_zero u.val)

theorem continuous_realize : Continuous (realize ρ stable) := by
  rw [(symmetry_chart_embedding S).continuous_iff]
  simp only [Function.comp_def,coords]
  exact continuous_subtype_val.prodMk continuous_const

/-- A path staying in the realized subgroup uniquely specifies its
operator at every time, continuously in the operator norm. -/
theorem paths (u v : range ρ) (p : Path (realize ρ stable u) (realize ρ stable v))
    (hp : ∀ t, p t ∈ range (realize ρ stable)) :
    ∃ q : Path u v, ∀ t, realize ρ stable (q t) = p t := by
  let f (t : unitInterval) := (chart (p t).val).1
  have hf : Continuous f := continuous_fst.comp
    ((symmetry_chart_embedding S).continuous.comp p.continuous)
  have mem (t) : f t ∈ range ρ := by
    obtain ⟨w,hw⟩ := hp t
    unfold f
    rw [← hw,coords]
    exact w.property
  let q : Path u v := ⟨⟨fun t => ⟨f t,mem t⟩,hf.subtype_mk mem⟩,
    Subtype.ext (by simp only [f,p.source,coords]), Subtype.ext (by simp only [f,p.target,coords])⟩
  refine ⟨q,?_⟩
  intro t
  obtain ⟨w,hw⟩ := hp t
  have eq : q t = w := by
    apply Subtype.ext
    change (chart (p t).val).1 = _
    rw [← hw,coords]
  exact (congrArg (realize ρ stable) eq).trans hw

theorem sector (label : V → I) (a11 : A11 ρ S label)
    {x y : V} (hx : x ∈ S.extremePoints ℝ) (hy : y ∈ S.extremePoints ℝ)
    (same : label x = label y) :
    ∃ g : Symmetry S, g.val x = y ∧
      ∃ p : Path 1 g, ∀ t, p t ∈ range (realize ρ stable) := by
  obtain ⟨u,⟨p⟩,hu⟩ := a11 x hx y hy same
  refine ⟨realize ρ stable u,hu,?_⟩
  rw [← realize_one ρ stable]
  exact ⟨p.map (continuous_realize ρ stable),fun t => ⟨p t,rfl⟩⟩

/-- Apply the result directly to a state set cut out by an affine
chart. This includes dimension reduction by redundant test removal. -/
theorem chart_sector {W : Type*} [AddCommGroup W] [Module ℝ W]
    (a : W →ᵃ[ℝ] V) {K : Set W} (mix : Convex ℝ K) (faithful : InjOn a K)
    (agree : a '' K = S) (label : V → I) (a11 : A11 ρ S label)
    {x y : W} (hx : x ∈ K.extremePoints ℝ) (hy : y ∈ K.extremePoints ℝ)
    (same : label (a x) = label (a y)) :
    ∃ g : Symmetry S, g.val (a x) = a y ∧
      ∃ p : Path 1 g, ∀ t, p t ∈ range (realize ρ stable) := by
  apply sector ρ stable label a11 _ _ same
  · rw [← agree]
    exact (pure_iff a mix faithful hx.1).mp hx
  · rw [← agree]
    exact (pure_iff a mix faithful hy.1).mp hy

include stable in
/-- When the sector really is unique, the same argument supplies
the transitivity statement used by the affine ball theorem. -/
theorem transitive (label : V → I) (a11 : A11 ρ S label)
    (single : ∀ x ∈ S.extremePoints ℝ, ∀ y ∈ S.extremePoints ℝ, label x = label y) :
    ∀ x ∈ S.extremePoints ℝ, ∀ y ∈ S.extremePoints ℝ,
      ∃ g : Symmetry S, Joined 1 g ∧ g.val x = y := by
  intro x hx y hy
  obtain ⟨g,hg,p,_⟩ := sector ρ stable label a11 hx hy (single _ hx _ hy)
  exact ⟨g,⟨p⟩,hg⟩

section Bit
open StateFromTests BitGeometry
variable {X B J T U : Type*} (E : Experiment X B J T U) {n : ℕ} (tests : Fin n → U)

theorem pure_bit (h1 : A1 (tables E)) (h7 : SourceNode.A7 E tests) (b : B) :
    E.bit b ∈ (range E.bit).extremePoints ℝ ↔
    StateFromTests.coords E tests b ∈ (range (StateFromTests.coords E tests)).extremePoints ℝ := by
  have inj : InjOn (select tests) (range E.bit) := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ e
    exact congrArg E.bit (h7 e)
  rw [← BitGeometry.projection E tests]
  exact pure_iff (select tests).toAffineMap h1 inj (mem_range_self b)

end Bit

end
end FromAxioms.PureReachability
