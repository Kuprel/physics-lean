import math.ObservableControls
import physics.PureReachability

open Theory.OperationalProperties

namespace Theory.ObservableControls
noncomputable section
open Set Symmetries Axioms PureReachability

variable {V G I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Group G]
  (ρ : G →* (V →L[ℝ] V)) {S : Set V} (stable : ∀ g, ρ g '' S = S)

variable [FiniteDimensional ℝ V]

theorem sector_paths (a11 : PureTransport ρ S)
    {x y : V} (hx : x ∈ S.extremePoints ℝ) (hy : y ∈ S.extremePoints ℝ) :
    ∃ u : realized ρ stable, Joined 1 u ∧ action ρ stable u x = y := by
  obtain ⟨v,hv,h⟩ := a11 x hx y hy
  refine ⟨embed ρ stable v,?_,by rw [apply_embed,h]⟩
  rw [← embed_one ρ stable]
  exact hv.map (identification ρ stable).continuous

theorem reconstruction (a11 : PureTransport ρ S) :
    AffineBit.SmoothlyTransitive S ∧ BitCoords.PurePaths (action ρ stable) S := by
  have h : BitCoords.PurePaths (action ρ stable) S :=
    fun x hx y hy => sector_paths ρ stable a11 hx hy
  exact ⟨transitive ρ stable a11,h⟩

theorem compact (geometry : FiniteShape S) (a10 : ClosedControls ρ) :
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

section Faithful
variable [TopologicalSpace G] [CompactSpace G]

theorem original_group (cont : ∀ x, Continuous fun g => ρ g x) (faith : Function.Injective ρ)
    (a11 : PureTransport ρ S) :
    BitCoords.PurePaths ρ S := by
  intro x hx y hy
  obtain ⟨u,hu,h⟩ := a11 x hx y hy
  let e := devices ρ cont faith
  have atOne : e 1 = ⟨1,1,map_one ρ⟩ := Subtype.ext (map_one ρ)
  have start := hu.map e.symm.continuous
  rw [← atOne,e.symm_apply_apply] at start
  have eq : ρ (e.symm u) = u.val := congrArg Subtype.val (e.apply_symm_apply u)
  exact ⟨e.symm u,start,by rw [eq,h]⟩
end Faithful

/-- The weaker sectorwise rule permits disconnected pure endpoints
even with a closed control image. -/
theorem sector_distinction :
    let σ : Unit →* (ℝ →L[ℝ] ℝ) := 1
    let K := Icc (0:ℝ) 1
    ClosedControls σ ∧ Sectorwise σ K id ∧ ¬ BitCoords.PurePaths σ K := by
  refine ⟨(finite_range _).isClosed,fun _ _ _ _ he => ⟨_,Joined.refl _,he⟩,?_⟩
  intro h
  have eq := Set.extremePoints_Icc (show (0:ℝ) ≤ 1 by norm_num)
  obtain ⟨g,_,hg⟩ := h 0 (by rw [eq]; simp) 1 (by rw [eq]; simp)
  exact zero_ne_one (show (0:ℝ) = 1 from hg)
end
end Theory.ObservableControls
