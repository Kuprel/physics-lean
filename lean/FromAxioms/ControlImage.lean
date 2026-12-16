import FromAxioms.SourceNode
import FromAxioms.Symmetries
import FromAxioms.BitCoords
import FromAxioms.PairTables

/-!
# Use the physical image of a control group

The original labels need no topology, compactness, or path lifting.
Take the subgroup of invertible operators actually induced by the
controls. It has the operator-norm topology. A10 and a full-dimensional
compact state body make it compact. A11 already gives paths in this
presentation. Pair actions transfer without any new controls.
-/
namespace FromAxioms.ControlImage
open Set Topology SourceNode Symmetries
noncomputable section
variable {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Group G] (ρ : G →* (V →L[ℝ] V)) {S : Set V}

abbrev Image := ↥(ρ.toHomUnits.range)
def act : Image ρ →* (V →L[ℝ] V) :=
  (Units.coeHom _).comp (ρ.toHomUnits.range.subtype)

theorem same : range (act ρ) = range ρ := by
  apply le_antisymm
  · rintro _ ⟨⟨u,g,rfl⟩,rfl⟩
    exact ⟨g,rfl⟩
  · rintro _ ⟨g,rfl⟩
    exact ⟨⟨ρ.toHomUnits g,g,rfl⟩,rfl⟩

theorem onto (stable : ∀ g, ρ g '' S ⊆ S) (g) : ρ g '' S = S := by
  apply le_antisymm (stable g)
  intro v hv
  refine ⟨ρ g⁻¹ v,stable _ ⟨_,hv,rfl⟩,?_⟩
  change (ρ g * ρ g⁻¹) v = v
  rw [← map_mul,mul_inv_cancel,map_one]
  rfl

theorem preserves (stable : ∀ g, ρ g '' S ⊆ S) (u : Image ρ) : act ρ u '' S ⊆ S := by
  obtain ⟨g,he⟩ := (same ρ).subset (Set.mem_range_self u)
  rw [← he]
  exact stable g

theorem continuous_apply (v : V) : Continuous fun u : Image ρ => act ρ u v :=
  (Units.continuous_val.comp continuous_subtype_val).clm_apply continuous_const

variable [FiniteDimensional ℝ V]

theorem embedding : IsEmbedding (act ρ) := by
  let _ := FiniteDimensional.complete ℝ V
  exact Units.isOpenEmbedding_val.isEmbedding.comp IsEmbedding.subtypeVal

theorem bounded (shape : FiniteShape S) (stable : ∀ g, ρ g '' S ⊆ S) :
    Bornology.IsBounded (range ρ) := by
  obtain ⟨C,_,bound⟩ := reversible_bounded shape.1 shape.2
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨C,?_⟩
  rintro _ ⟨g,rfl⟩
  let e := (ContinuousLinearEquiv.ofUnit (ρ.toHomUnits g)).toLinearEquiv.toAffineEquiv
  have h : e ∈ reversible S := (mem_reversible).mpr (onto ρ stable g)
  exact (bound e h).1

theorem compact (shape : FiniteShape S) (stable : ∀ g, ρ g '' S ⊆ S)
    (a10 : A10 ρ) : CompactSpace (Image ρ) := by
  rw [← isCompact_univ_iff,(embedding ρ).isCompact_iff,Set.image_univ,same]
  exact Metric.isCompact_of_isClosed_isBounded a10 (bounded ρ shape stable)

def coordinates : Image ρ ≃ₜ range ρ :=
  (embedding ρ).toHomeomorph.trans (Homeomorph.setCongr (same ρ))

theorem paths {I : Type*} (sector : V → I) (a11 : A11 ρ S sector)
    (single : ∀ x ∈ S.extremePoints ℝ, ∀ y ∈ S.extremePoints ℝ, sector x = sector y) :
    BitCoords.PurePaths (act ρ) S := by
  intro x hx y hy
  obtain ⟨u,path,move⟩ := a11 x hx y hy (single x hx y hy)
  let e := coordinates ρ
  have eq : e 1 = (⟨1,1,map_one ρ⟩ : range ρ) := Subtype.ext (map_one (act ρ))
  rw [← eq] at path
  have h := path.map e.symm.continuous
  rw [e.symm_apply_apply] at h
  have he : act ρ (e.symm u) = u.val := congrArg Subtype.val (e.apply_symm_apply u)
  exact ⟨e.symm u,h,by rw [he,move]⟩

open StateCount PairTables
omit [FiniteDimensional ℝ V] in
theorem pair {A P : System} {H : Type*} [Group H] {C : WeightedChart A S}
    {L : LocalTables A A P} {hi : (interior S).Nonempty} {D : PairAction C L H}
    (controls : LocalChanges C L hi D ρ) : LocalChanges C L hi D (act ρ) := by
  intro u v
  obtain ⟨g,hg⟩ := (same ρ).subset (Set.mem_range_self u)
  obtain ⟨k,hk⟩ := (same ρ).subset (Set.mem_range_self v)
  obtain ⟨f,he⟩ := controls g k
  refine ⟨f,fun z => ?_⟩
  simpa only [liftChange,hg,hk] using he z

end
end FromAxioms.ControlImage
