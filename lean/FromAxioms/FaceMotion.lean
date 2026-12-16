import FromAxioms.CalibratedPair

/-!
# Control settings and the transfer of sharp outcomes

H027 is automatic for a measured affine response following a control.
H028 follows when the A11 actions are implemented
in the same calibrated coordinates. The proof of unique sharp outcomes
itself uses neither hypothesis.
-/
namespace FromAxioms.FaceMotion
noncomputable section
open Set StateCount Laboratory Reconstruction PairTables

variable {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Group G]
    (ρ : G →* (V →L[ℝ] V))

theorem continuous [FiniteDimensional ℝ V] {I W : Type*} [AddCommGroup W] [Module ℝ W]
    (S : Set W) (v : W → V) (q : I → V →ᵃ[ℝ] ℝ)
    (d : I → range ρ → Module.Dual ℝ W)
    (read : ∀ i u x, x ∈ S → d i u x = q i (u.val (v x))) :
    ∀ i x, x ∈ S → Continuous fun u => d i u x := by
  intro i x hx
  simp_rw [fun u => read i u x hx]
  exact (q i).continuous_of_finiteDimensional.comp
    (continuous_subtype_val.clm_apply continuous_const)

variable {F : ℕ → StateCount.System} {T : Tomography F} {L : Labs T}
    (D : Dynamics L) {S : Set V} (C : WeightedChart (F 2) S)
    (rem : TestExtension.Subspaces (observed D)) (cal : UnitOnBase (L.tests 2).weight C)

include rem cal in
theorem pure (e : Module.Dual ℝ (F 2).Space) (he : e ∈ (observed D 2).effects)
    (no : ∃ y ∈ (observed D 2).states, e y = 0)
    {x} (hx : x ∈ (observed D 2).states) (yes : e x = 1) :
    (C.coords x).2 ∈ S.extremePoints ℝ := by
  have onto : Function.Surjective (homog C) :=
    (LinearMap.dualMap_surjective_of_injective
      (StateCount.System.injective C.coords C.faithful)).comp weightedRule.surjective
  obtain ⟨q,rfl⟩ := onto e
  apply CalibratedPair.pure_of_unique q _ (CalibratedPair.coords_mem D C cal hx)
  · exact (homog_unit C q (CalibratedPair.unit D C cal hx)).symm.trans yes
  · apply BinarySubspaces.single_level_face D C rem cal q he
    obtain ⟨y,hy,y0⟩ := no
    exact ⟨_,CalibratedPair.coords_mem D C cal hy,
      (homog_unit C q (CalibratedPair.unit D C cal hy)).symm.trans y0⟩
  · intro a ha
    obtain ⟨y,hy,eq⟩ := BinarySubspaces.preparation D C cal ha
    rw [← homog_unit C q eq]
    exact (observed D 2).valid _ he hy

include rem cal in
/-- H028 for any chosen omitted test that attains both binary outcomes. -/
theorem transfer {I : Type*} (label : V → I) (a11 : SourceNode.A11 ρ S label)
    (implemented : ∀ g, ∃ u ∈ (observed D 2).changes, ∀ x ∈ (observed D 2).states,
      (C.coords (u x)).2 = ρ g (C.coords x).2)
    (p : Module.Dual ℝ (F 2).Space) (hp : p ∈ (observed D 2).effects)
    (p0 : ∃ y ∈ (observed D 2).states, p y = 0)
    (p1 : ∃ z ∈ (observed D 2).states, p z = 1) :
    ∀ e ∈ (observed D 2).effects, (∃ a ∈ (observed D 2).states, e a = 0) →
      (∃ b ∈ (observed D 2).states, e b = 1) →
        ∃ u ∈ (observed D 2).changes, InjOn u (observed D 2).states ∧
          ∀ x ∈ (observed D 2).states, e x = 1 → p (u x) = 0 := by
  obtain ⟨y,hy,py⟩ := p0
  obtain ⟨z,hz,pz⟩ := p1
  have yp := pure D C rem cal _ ((L.tests 2).complement p hp)
    ⟨z,hz,sub_eq_zero.mpr (hz.2.trans pz.symm)⟩ hy
    (by rw [LinearMap.sub_apply,py,sub_zero]; exact hy.2)
  rintro e he no ⟨b,hb,eb⟩
  have bp := pure D C rem cal e he no hb eb
  obtain ⟨⟨_,g,rfl⟩,_,move⟩ := a11.reach _ bp _ yp
  obtain ⟨u,hu,act⟩ := implemented g
  have into := ModelOperations.moves (observed D 2) hu
  have inj : InjOn (fun x => (C.coords x).2) (observed D 2).states :=
    fun x hx y hy h => C.faithful hx.1 hy.1 (Prod.ext ((cal x hx).trans (cal y hy).symm) h)
  refine ⟨u,hu,?_,?_⟩
  · intro x hx t ht eq
    apply inj hx ht
    apply (PureReachability.equiv ρ ⟨_,mem_range_self g⟩).injective
    exact (act _ hx).symm.trans ((congrArg (fun a => (C.coords a).2) eq).trans (act _ ht))
  · intro x hx yes
    have same := BinarySubspaces.unique_yes D rem e he no ⟨hx,yes⟩ ⟨hb,eb⟩
    have eq : u b = y := inj (into hb) hy ((act _ hb).trans move)
    rwa [same,eq]

end
end FromAxioms.FaceMotion
