import FromAxioms.AffineControlCharts
import FromAxioms.Apart

/-!
# Pure paths for the weighted preparations in the reconstruction

The span hypothesis of the general chart theorem follows from the
difference decomposition of weighted preparations. Normalizing by
the first chart coordinate gives exactly the indicated convex body.
-/
namespace FromAxioms.WeightedReachability
noncomputable section
open Set StateCount Apart ModelOperations SourceNode AffineControlCharts

variable {A : StateCount.System} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {K : Set W}

theorem base_spans (w : Weight A) : Submodule.span ℝ (base w) = ⊤ := by
  let P := Submodule.span ℝ (base w)
  have mem (x : A.Space) (hx : x ∈ A.cone) : x ∈ P := by
    by_cases h : x = 0
    · rw [h]; exact P.zero_mem
    obtain ⟨a,ha,e⟩ := normalize w hx h
    rw [e]
    exact P.smul_mem _ (Submodule.subset_span ha)
  apply Submodule.eq_top_iff'.mpr
  intro x
  obtain ⟨a,ha,b,hb,e⟩ := A.difference x
  rw [e]
  exact P.sub_mem (mem a ha) (mem b hb)

variable (C : WeightedChart A K)

def weight : Weight A where
  total := (LinearMap.fst ℝ ℝ W).comp C.coords
  pos x hx hn := by
    obtain ⟨t,ht,u,_,e⟩ := C.image.subset ⟨x,hx,rfl⟩
    change 0 < (C.coords x).1
    rw [e]
    change 0 < t * 1
    rw [mul_one]
    exact ht.lt_of_ne' fun h => hn (C.faithful hx (show (0 : A.Space) ∈ A.cone from A.zero)
      (by rw [e,h,zero_smul,map_zero]))

def read : A.Space →ₗ[ℝ] W := (LinearMap.snd ℝ ℝ W).comp C.coords

theorem normalized : read C '' base (weight C) = K := by
  ext u
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨t,_,v,hv,e⟩ := C.image.subset ⟨x,hx.1,rfl⟩
    have one : t = 1 := by
      have h : (C.coords x).1 = 1 := hx.2
      rw [e] at h
      exact (mul_one t).symm.trans h
    rw [one,one_smul] at e
    change (C.coords x).2 ∈ K
    rw [e]
    exact hv
  · intro hu
    obtain ⟨x,hx,e⟩ := C.image.symm.subset
      (show ((1:ℝ),u) ∈ _ from ⟨1,zero_le_one,u,hu,(one_smul ℝ _).symm⟩)
    exact ⟨x,⟨hx,congrArg Prod.fst e⟩,congrArg Prod.snd e⟩

theorem separates : InjOn (read C) (base (weight C)) := by
  intro x hx y hy e
  exact C.faithful hx.1 hy.1 (Prod.ext (hx.2.trans hy.2.symm) e)

theorem pure {x : A.Space} (hx : x ∈ base (weight C)) :
    x ∈ (base (weight C)).extremePoints ℝ ↔ read C x ∈ K.extremePoints ℝ := by
  have h := PureReachability.pure_iff (read C).toAffineMap (base_convex _) (separates C) hx
  change x ∈ _ ↔ read C x ∈ (⇑(read C) '' base (weight C)).extremePoints ℝ at h
  rwa [normalized] at h

variable {G I : Type*} [Group G] {O : Operations V} {ρ : G →* (V →L[ℝ] V)}
    (e : A.Space ≃ₗ[ℝ] V) (present : O.states = e '' base (weight C))
    (allowed : ∀ g, (ρ g).toLinearMap ∈ O.changes)

include present in
theorem spans : Submodule.span ℝ O.states = ⊤ := by
  rw [present]
  change Submodule.span ℝ (⇑e.toLinearMap '' base (weight C)) = ⊤
  rw [← Submodule.map_span,base_spans,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr e.surjective

variable [FiniteDimensional ℝ W]

def model (present : O.states = e '' base (weight C))
    (allowed : ∀ g, (ρ g).toLinearMap ∈ O.changes) (hi : (interior K).Nonempty) :
    Chart O ρ K where
  read := ((read C).comp e.symm.toLinearMap).toAffineMap
  mix := by
    rw [A1,present]
    exact (base_convex _).linear_image e.toLinearMap
  separate := by
    rw [present]
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    change read C (e.symm (e x)) = read C (e.symm (e y)) at he
    rw [e.symm_apply_apply,e.symm_apply_apply] at he
    exact congrArg e (separates C hx hy he)
  image := by
    rw [present,image_image]
    refine Eq.trans ?_ (normalized C)
    exact image_congr fun x _ => congrArg (read C) (e.symm_apply_apply x)
  reduced := by
    have hv := (base_convex (weight C)).linear_image (read C)
    rw [normalized] at hv
    exact hv.interior_nonempty_iff_affineSpan_eq_top.mp hi
  allowed := allowed


variable [FiniteDimensional ℝ V]

/-- The normalized state span and the affine inverse are consequences
of the weighted model. No transitivity hypothesis is used beyond A11. -/
theorem reachability (hi : (interior K).Nonempty) (label : V → I)
    (a11 : A11 ρ O.states label) :
    let M := model C e present allowed hi
    BijOn M.read (O.states.extremePoints ℝ) (K.extremePoints ℝ) ∧
    (∀ u v : range ρ, ∀ p : Path (M.realize u) (M.realize v),
      (∀ t, p t ∈ range M.realize) → ∃! q : Path u v, ∀ t, M.realize (q t) = p t) ∧
    M.SectorTransitive label :=
  (model C e present allowed hi).given_pure_state_reachability (spans C e present) label a11

end
end FromAxioms.WeightedReachability
