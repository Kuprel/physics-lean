import FromAxioms.PureReachability

/-!
# Pure-state reachability in faithful affine coordinates

A laboratory is represented on its state span. A chart need only
separate physical states, and its target is reduced to their affine
span. We construct its affine inverse on states, transport every
realized control, and recover continuous paths in the operator norm.
-/
namespace FromAxioms.AffineControlCharts
noncomputable section
open Set Filter Topology Symmetries ModelOperations SourceNode

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A possible kernel transverse to the preparation set does not
obstruct decoding. A relative interior point detects every direction
in the affine span by moving a sufficiently small positive distance. -/
theorem decoder [FiniteDimensional ℝ V] {S : Set V} (mix : Convex ℝ S)
    (a : V →ᵃ[ℝ] W) (faithful : InjOn a S) :
    ∃ r : W →ᵃ[ℝ] V, LeftInvOn r a S := by
  rcases S.eq_empty_or_nonempty with h|h
  · exact ⟨0,by simp [h,LeftInvOn]⟩
  have interior := h.intrinsicInterior mix
  rw [intrinsicInterior,image_nonempty] at interior
  obtain ⟨o,ho⟩ := interior
  let A := affineSpan ℝ S
  let _ : Nonempty A := ⟨o⟩
  let D := A.direction
  let L := a.linear.comp D.subtype
  have hz : (o : V) ∈ S := (show o ∈ (Subtype.val ⁻¹' S : Set A) from interior_subset ho)
  have ker : LinearMap.ker L = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro d hd
    let f := fun t : ℝ => t • d +ᵥ o
    have hc : Continuous f := by unfold f; fun_prop
    have hm : ∀ᶠ t in 𝓝[>] (0:ℝ), (f t).val ∈ S := by
      have eq : f 0 = o := by simp [f]
      have H : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 o) :=
        eq ▸ (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
      exact H.eventually (mem_interior_iff_mem_nhds.mp ho)
    obtain ⟨t,ht,ht'⟩ := (hm.and self_mem_nhdsWithin).exists
    have hEq : a (f t).val = a o := by
      change a (t • d.val +ᵥ (o : V)) = _
      rw [AffineMap.map_vadd,map_smul,show a.linear d.val = 0 from hd,smul_zero,zero_vadd]
    have hs : t • d.val = 0 := add_right_cancel
      (show t • d.val + o.val = 0 + o.val by rw [zero_add]; exact faithful ht hz hEq)
    exact Subtype.ext ((smul_eq_zero.mp hs).resolve_left (ne_of_gt ht'))
  let R := D.subtype.comp L.leftInverse
  let shift := (LinearMap.id : W →ₗ[ℝ] W).toAffineMap - AffineMap.const ℝ W (a o)
  refine ⟨R.toAffineMap.comp shift + AffineMap.const ℝ W o.val,?_⟩
  intro x hx
  let d : D := ⟨x -ᵥ o.val,AffineSubspace.vsub_mem_direction
    (subset_affineSpan ℝ S hx) o.property⟩
  have hd : a x - a o = L d := (a.linearMap_vsub x o).symm
  change (L.leftInverse (a x - a o)).val + o.val = x
  rw [hd,LinearMap.leftInverse_apply_of_inj ker]
  exact sub_add_cancel x o.val


variable {G I : Type*} [Group G] {O : Operations V} {ρ : G →* (V →L[ℝ] V)} {K : Set W}

/-- The chart lists the physical preparations and their distinct readings.
Reduction means that the target has no unused affine directions. No pure
states, inverse chart, coordinate controls or paths are input. -/
structure Chart (O : Operations V) (ρ : G →* (V →L[ℝ] V)) (K : Set W) where
  read : V →ᵃ[ℝ] W
  mix : A1 O
  separate : InjOn read O.states
  image : read '' O.states = K
  reduced : affineSpan ℝ K = ⊤
  allowed : ∀ g, (ρ g).toLinearMap ∈ O.changes

namespace Chart
variable (C : Chart O ρ K)

theorem pure {x : V} (hx : x ∈ O.states) :
    x ∈ O.states.extremePoints ℝ ↔ C.read x ∈ K.extremePoints ℝ := by
  have h := PureReachability.pure_iff C.read C.mix C.separate hx
  rwa [C.image] at h

theorem pure_image : C.read '' O.states.extremePoints ℝ = K.extremePoints ℝ := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (C.pure hx.1).mp hx
  · intro hy
    obtain ⟨x,hx,rfl⟩ := C.image.symm.subset hy.1
    exact ⟨x,(C.pure hx).mpr hy,rfl⟩

include C in
theorem stable (u : range ρ) : u.val '' O.states = O.states := by
  obtain ⟨_,g,rfl⟩ := u
  exact O.onto _ (C.allowed g)

variable [FiniteDimensional ℝ V]

def back := (decoder C.mix C.read C.separate).choose

theorem inverse {x : V} (hx : x ∈ O.states) : C.back (C.read x) = x :=
  (decoder C.mix C.read C.separate).choose_spec hx

def action (u : range ρ) : W →ᵃ[ℝ] W :=
  C.read.comp (u.val.toLinearMap.toAffineMap.comp C.back)

theorem apply_state (u : range ρ) {x : V} (hx : x ∈ O.states) :
    C.action u (C.read x) = C.read (u.val x) := by
  change C.read (u.val (C.back (C.read x))) = _
  rw [C.inverse hx]

theorem permutes (u : range ρ) : C.action u '' K = K := by
  calc
    _ = (C.action u ∘ C.read) '' O.states := by rw [image_comp,C.image]
    _ = (C.read ∘ u.val) '' O.states := image_congr fun _ hx => C.apply_state u hx
    _ = _ := by rw [image_comp,C.stable,C.image]

theorem undo {u v : range ρ} (h : ∀ x, v.val (u.val x) = x) :
    Function.LeftInverse (C.action v) (C.action u) := by
  have eq : (C.action v).comp (C.action u) = AffineMap.id ℝ W := by
    apply AffineMap.ext_on C.reduced
    intro y hy
    obtain ⟨x,hx,rfl⟩ := C.image.symm.subset hy
    have hu : u.val x ∈ O.states := (C.stable u).subset (mem_image_of_mem _ hx)
    rw [AffineMap.comp_apply,C.apply_state u hx,C.apply_state v hu,h]
    rfl
  exact fun x => DFunLike.congr_fun eq x

theorem bijective (u : range ρ) : Function.Bijective (C.action u) := by
  obtain ⟨_,g,rfl⟩ := u
  let v : range ρ := ⟨ρ g⁻¹,g⁻¹,rfl⟩
  refine ⟨(C.undo (v := v) ?_).injective,(C.undo (u := v) ?_).surjective⟩
  · intro x
    change (ρ g⁻¹ * ρ g) x = x
    rw [← map_mul,inv_mul_cancel,map_one]
    rfl
  · intro x
    change (ρ g * ρ g⁻¹) x = x
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl

def realize (u : range ρ) : Symmetry K :=
  ⟨AffineEquiv.ofBijective (C.bijective u),C.permutes u⟩

theorem realizes (u : range ρ) {x : V} (hx : x ∈ O.states) :
    (C.realize u).val (C.read x) = C.read (u.val x) := C.apply_state u hx

theorem identity : C.realize ⟨1,1,map_one ρ⟩ = 1 := by
  have eq : C.action ⟨1,1,map_one ρ⟩ = AffineMap.id ℝ W := by
    apply AffineMap.ext_on C.reduced
    intro y hy
    obtain ⟨x,hx,rfl⟩ := C.image.symm.subset hy
    rw [C.apply_state _ hx]
    rfl
  exact Subtype.ext (AffineEquiv.ext fun x => DFunLike.congr_fun eq x)


variable [FiniteDimensional ℝ W]

theorem continuous : Continuous C.realize := by
  rw [(symmetry_chart_embedding K).continuous_iff]
  apply Continuous.prodMk
  · apply continuous_clm_apply.mpr
    intro y
    exact C.read.linear.continuous_of_finiteDimensional.comp
      (continuous_subtype_val.clm_apply (continuous_const (y := C.back.linear y)))
  · exact C.read.continuous_of_finiteDimensional.comp
      (continuous_subtype_val.clm_apply (continuous_const (y := C.back 0)))

theorem evaluate (y : W) : Continuous fun f : Symmetry K => f.val y := by
  have h := (symmetry_chart_embedding K).continuous
  have d (f : Symmetry K) :
      f.val y = (chart f.val).1 y + (chart f.val).2 :=
    congrFun f.val.toAffineMap.decomp y
  simp_rw [d]
  exact (h.fst.clm_apply continuous_const).add h.snd

omit [FiniteDimensional ℝ W] in
theorem recover (u : range ρ) {x : V} (hx : x ∈ O.states) :
    C.back ((C.realize u).val (C.read x)) = u.val x := by
  rw [C.realizes u hx]
  exact C.inverse ((C.stable u).subset (mem_image_of_mem _ hx))

variable (span : Submodule.span ℝ O.states = ⊤)

include span in
omit [FiniteDimensional ℝ W] in
theorem injective : Function.Injective C.realize := by
  intro u v e
  apply Subtype.ext
  have eq : u.val.toLinearMap = v.val.toLinearMap := by
    apply LinearMap.ext_on span
    intro x hx
    exact (C.recover u hx).symm.trans (by rw [e]; exact C.recover v hx)
  exact ContinuousLinearMap.ext (fun x => DFunLike.congr_fun eq x)

include span in
/-- On the state span, observing the continuous motion of preparations
recovers continuity in the physical operator norm. -/
theorem reflect {X : Type*} [TopologicalSpace X] (u : X → range ρ)
    (hc : Continuous (C.realize ∘ u)) : Continuous u := by
  apply IsInducing.subtypeVal.continuous_iff.mpr
  apply continuous_clm_apply.mpr
  intro x
  have hx := (Submodule.eq_top_iff'.mp span) x
  induction hx using Submodule.span_induction with
  | mem y hy =>
    have h := C.back.continuous_of_finiteDimensional.comp ((evaluate (C.read y)).comp hc)
    simpa only [Function.comp_def,C.recover _ hy] using h
  | zero => simp only [map_zero]; exact continuous_const
  | add x y _ _ hx hy =>
    simp only [map_add]
    exact hx.add hy
  | smul a x _ hx =>
    simp only [map_smul]
    exact hx.const_smul a


/-- The range is essential. The laboratory need not implement every
mathematical symmetry of the convex body. -/
def controls (full : Submodule.span ℝ O.states = ⊤) :
    range ρ ≃ₜ range C.realize where
  toEquiv := Equiv.ofInjective C.realize (C.injective full)
  continuous_toFun := C.continuous.subtype_mk _
  continuous_invFun := by
    let e := Equiv.ofInjective C.realize (C.injective full)
    apply C.reflect full
    change Continuous (C.realize ∘ e.symm)
    have eq : C.realize ∘ e.symm = (Subtype.val : range C.realize → Symmetry K) :=
      funext fun u => congrArg Subtype.val (e.apply_symm_apply u)
    rw [eq]
    exact continuous_subtype_val

include span in
theorem paths (u v : range ρ) (p : Path (C.realize u) (C.realize v))
    (hp : ∀ t, p t ∈ range C.realize) :
    ∃! q : Path u v, ∀ t, C.realize (q t) = p t := by
  let e := C.controls span
  let f := fun t => e.symm (⟨p t,hp t⟩ : range C.realize)
  have hf : Continuous f := e.symm.continuous.comp (p.continuous.subtype_mk hp)
  have eq (t) : C.realize (f t) = p t :=
    congrArg Subtype.val (e.apply_symm_apply ⟨p t,hp t⟩)
  refine ⟨⟨⟨f,hf⟩,C.injective span ((eq 0).trans p.source),
    C.injective span ((eq 1).trans p.target)⟩,eq,?_⟩
  intro q hq
  exact Path.ext (funext fun t => C.injective span ((hq t).trans (eq t).symm))

def SectorTransitive (label : V → I) : Prop :=
  ∀ x ∈ K.extremePoints ℝ, ∀ y ∈ K.extremePoints ℝ, label (C.back x) = label (C.back y) →
    ∃ f : Symmetry K, f.val x = y ∧ ∃ p : Path 1 f, ∀ t, p t ∈ range C.realize

/-- The A11 path is transported for every pure pair with the same label. -/
theorem transitive (label : V → I) (a11 : A11 ρ O.states label) :
    C.SectorTransitive label := by
  intro x hx y hy same
  obtain ⟨a,ha,rfl⟩ := C.pure_image.symm.subset hx
  obtain ⟨b,hb,rfl⟩ := C.pure_image.symm.subset hy
  rw [C.inverse ha.1,C.inverse hb.1] at same
  obtain ⟨u,⟨p⟩,hu⟩ := a11 a ha b hb same
  refine ⟨C.realize u,(C.realizes u ha.1).trans (congrArg C.read hu),?_⟩
  rw [← C.identity]
  exact ⟨p.map C.continuous,fun t => ⟨p t,rfl⟩⟩


include span in
theorem sector_iff (label : V → I) :
    C.SectorTransitive label ↔ A11 ρ O.states label := by
  refine ⟨?_,C.transitive label⟩
  intro reach x hx y hy same
  have labelEq : label (C.back (C.read x)) = label (C.back (C.read y)) := by
    rwa [C.inverse hx.1,C.inverse hy.1]
  obtain ⟨f,hf,p,hp⟩ := reach _ ((C.pure hx.1).mp hx) _ ((C.pure hy.1).mp hy) labelEq
  have mem : f ∈ range C.realize := p.target ▸ hp 1
  obtain ⟨u,rfl⟩ := mem
  have e : u.val x = y := by
    apply C.separate ((C.stable u).subset (mem_image_of_mem _ hx.1)) hy.1
    exact (C.realizes u hx.1).symm.trans hf
  have path : ∃ p : Path 1 (C.realize u), ∀ t, p t ∈ range C.realize := ⟨p,hp⟩
  rw [← C.identity] at path
  obtain ⟨q,hq⟩ := path
  obtain ⟨r,_,_⟩ := C.paths span _ _ q hq
  exact ⟨u,⟨r⟩,e⟩

include span in
/-- The three clauses of given-pure-state-reachability. -/
theorem given_pure_state_reachability (label : V → I) (a11 : A11 ρ O.states label) :
    BijOn C.read (O.states.extremePoints ℝ) (K.extremePoints ℝ) ∧
    (∀ u v : range ρ, ∀ p : Path (C.realize u) (C.realize v),
      (∀ t, p t ∈ range C.realize) → ∃! q : Path u v, ∀ t, C.realize (q t) = p t) ∧
    C.SectorTransitive label := by
  refine ⟨?_,C.paths span,C.transitive label a11⟩
  rw [← C.pure_image]
  exact (C.separate.mono fun _ h => h.1).bijOn_image

end Chart

end
end FromAxioms.AffineControlCharts
