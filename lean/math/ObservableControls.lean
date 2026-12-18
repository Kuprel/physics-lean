import math.PureReachability

/-!
# The realized control group for pure-state reachability

Use the image of the devices in the affine symmetry group. A path
in this group records exactly the observable control at each time.
Transitivity by paths connects all pure pairs in this same group.
-/
namespace Theory.ObservableControls
noncomputable section
open Set Symmetries PureReachability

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
end Faithful
end
end Theory.ObservableControls
