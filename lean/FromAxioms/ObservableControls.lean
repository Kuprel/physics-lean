import FromAxioms.PureReachability
import FromAxioms.BitCoords
import FromAxioms.AffineBit

/-!
# The realized control group for pure-state reachability

Use the image of the devices in the affine symmetry group. A path
in this group records exactly the observable control at each time.
A11 is sectorwise. The versions in AffineBit and BitCoords quantify
over *all* pure pairs and therefore require a common sector.
-/
namespace FromAxioms.ObservableControls
noncomputable section
open Set Symmetries SourceNode PureReachability

variable {V G I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Group G]
  (ρ : G →* (V →L[ℝ] V)) {S : Set V} (stable : ∀ g, ρ g '' S = S)

def realized (stable : ∀ g, ρ g '' S = S) : Subgroup (Symmetry S) where
  carrier := range (realize ρ stable)
  one_mem' := ⟨_,realize_one ρ stable⟩
  mul_mem' := by
    rintro _ _ ⟨⟨_,g,rfl⟩,rfl⟩ ⟨⟨_,h,rfl⟩,rfl⟩
    refine ⟨⟨ρ (g*h),g*h,rfl⟩,Subtype.ext (AffineEquiv.ext fun x => ?_)⟩
    change ρ (g*h) x = ρ g (ρ h x)
    rw [map_mul]
    rfl
  inv_mem' := by
    rintro _ ⟨⟨_,g,rfl⟩,rfl⟩
    refine ⟨⟨ρ g⁻¹,g⁻¹,rfl⟩,?_⟩
    apply eq_inv_of_mul_eq_one_left
    refine Subtype.ext (AffineEquiv.ext fun x => ?_)
    change (ρ g⁻¹ * ρ g) x = x
    rw [← map_mul,inv_mul_cancel,map_one]
    rfl

def embed (u : range ρ) : realized ρ stable :=
  ⟨realize ρ stable u,mem_range_self u⟩

theorem embed_one : embed ρ stable ⟨1,1,map_one ρ⟩ = 1 :=
  Subtype.ext (realize_one ρ stable)

variable [FiniteDimensional ℝ V]

def action : realized ρ stable →* (V →L[ℝ] V) where
  toFun f := (chart f.val.val).1
  map_one' := ContinuousLinearMap.ext fun _ => rfl
  map_mul' _ _ := ContinuousLinearMap.ext fun _ => rfl

theorem apply_embed (u : range ρ) : action ρ stable (embed ρ stable u) = u.val :=
  congrArg Prod.fst (coords ρ stable u)

theorem same_actions : range (action ρ stable) = range ρ := by
  ext f
  constructor
  · rintro ⟨⟨_,u,rfl⟩,rfl⟩
    exact (apply_embed ρ stable u).symm ▸ u.property
  · intro hf
    exact ⟨embed ρ stable ⟨f,hf⟩,apply_embed ρ stable ⟨f,hf⟩⟩

theorem continuous_action : Continuous (action ρ stable) :=
  ((symmetry_chart_embedding S).continuous.comp continuous_subtype_val).fst

theorem observable (u : realized ρ stable) (x : V) :
    action ρ stable u x = u.val.val x := by
  obtain ⟨_,v,rfl⟩ := u
  exact DFunLike.congr_fun (apply_embed ρ stable v) x

def identification : range ρ ≃ₜ realized ρ stable where
  toFun := embed ρ stable
  invFun u := ⟨action ρ stable u,(same_actions ρ stable).subset (mem_range_self u)⟩
  left_inv u := Subtype.ext (apply_embed ρ stable u)
  right_inv u := by
    apply Subtype.ext
    exact Subtype.ext (AffineEquiv.ext fun x => observable ρ stable u x)
  continuous_toFun := (continuous_realize ρ stable).subtype_mk _
  continuous_invFun := (continuous_action ρ stable).subtype_mk _

theorem sector_paths (label : V → I) (a11 : A11 ρ S label)
    {x y : V} (hx : x ∈ S.extremePoints ℝ) (hy : y ∈ S.extremePoints ℝ)
    (eq : label x = label y) :
    ∃ u : realized ρ stable, Joined 1 u ∧ action ρ stable u x = y := by
  obtain ⟨v,hv,h⟩ := a11 x hx y hy eq
  refine ⟨embed ρ stable v,?_,by rw [apply_embed,h]⟩
  rw [← embed_one ρ stable]
  exact hv.map (identification ρ stable).continuous

theorem reconstruction (label : V → I) (a11 : A11 ρ S label)
    (single : ∀ x ∈ S.extremePoints ℝ, ∀ y ∈ S.extremePoints ℝ, label x = label y) :
    AffineBit.SmoothlyTransitive S ∧ BitCoords.PurePaths (action ρ stable) S := by
  have h : BitCoords.PurePaths (action ρ stable) S :=
    fun x hx y hy => sector_paths ρ stable label a11 hx hy (single x hx y hy)
  exact ⟨transitive ρ stable label a11 single,h⟩


theorem compact (geometry : FiniteShape S) (a10 : A10 ρ) :
    CompactSpace (realized ρ stable) := by
  obtain ⟨B,_,bound⟩ := reversible_bounded geometry.1 geometry.2
  have hb : Bornology.IsBounded (range ρ) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨B,?_⟩
    intro f hf
    let u : range ρ := ⟨f,hf⟩
    have h := (bound _ (realize ρ stable u).property).1
    rw [coords] at h
    exact h
  let _ : CompactSpace (range ρ) :=
    isCompact_iff_compactSpace.mp (Metric.isCompact_of_isClosed_isBounded a10 hb)
  exact (identification ρ stable).compactSpace

theorem topological_group (geometry : FiniteShape S) :
    IsTopologicalGroup (realized ρ stable) := by
  let _ := symmetry_topologicalGroup_of_finiteShape geometry
  infer_instance

section Faithful
variable [TopologicalSpace G] [CompactSpace G]

/-- A faithful compact device presentation admits the same paths as
its operator image. This recovers the result also for that original
presentation, without postulating a device-path lift. -/
def devices (cont : ∀ x, Continuous fun g => ρ g x) (faith : Function.Injective ρ) :
    G ≃ₜ range ρ where
  toEquiv := Equiv.ofInjective ρ faith
  continuous_toFun := (continuous_clm_apply.mpr cont).subtype_mk _
  continuous_invFun := by
    let e := Equiv.ofInjective ρ faith
    rw [((continuous_clm_apply.mpr cont).isClosedEmbedding faith).isEmbedding.continuous_iff]
    change Continuous (ρ ∘ e.symm)
    have eq : ρ ∘ e.symm = (Subtype.val : range ρ → (V →L[ℝ] V)) :=
      funext fun u => congrArg Subtype.val (e.apply_symm_apply u)
    rw [eq]
    exact continuous_subtype_val

theorem original_group (cont : ∀ x, Continuous fun g => ρ g x) (faith : Function.Injective ρ)
    (label : V → I) (a11 : A11 ρ S label)
    (single : ∀ x ∈ S.extremePoints ℝ, ∀ y ∈ S.extremePoints ℝ, label x = label y) :
    BitCoords.PurePaths ρ S := by
  intro x hx y hy
  obtain ⟨u,hu,h⟩ := a11 x hx y hy (single _ hx _ hy)
  let e := devices ρ cont faith
  have atOne : e 1 = ⟨1,1,map_one ρ⟩ := Subtype.ext (map_one ρ)
  have start := hu.map e.symm.continuous
  rw [← atOne,e.symm_apply_apply] at start
  have eq : ρ (e.symm u) = u.val := congrArg Subtype.val (e.apply_symm_apply u)
  exact ⟨e.symm u,start,by rw [eq,h]⟩

end Faithful

/-- The single-sector clause cannot simply be dropped from the
all-pairs conclusion. This interval has distinct pure endpoints and
a closed control image satisfying A11 with the prescribed labels. -/
theorem sector_distinction :
    let σ : Unit →* (ℝ →L[ℝ] ℝ) := 1
    let K := Icc (0:ℝ) 1
    A10 σ ∧ A11 σ K id ∧ ¬ BitCoords.PurePaths σ K := by
  refine ⟨(finite_range _).isClosed,fun _ _ _ _ he => ⟨_,Joined.refl _,he⟩,?_⟩
  intro h
  have eq := Set.extremePoints_Icc (show (0:ℝ) ≤ 1 by norm_num)
  obtain ⟨g,_,hg⟩ := h 0 (by rw [eq]; simp) 1 (by rw [eq]; simp)
  exact zero_ne_one (show (0:ℝ) = 1 from hg)

end
end FromAxioms.ObservableControls
