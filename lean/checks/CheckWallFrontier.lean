import checks.CheckWallPacking

/-!
# The registered U24 target for matched Wilson walls implies U18

This module requires the separate Wilson interfaces. The span condition
allows a box-dependent number of translated detectors. It gives an
explicit spectral estimate for the weaker, variable-fraction test.
-/
namespace WilsonPublicCheck
noncomputable section
set_option autoImplicit false
open Theory UnsolvedTargets UnsolvedTargets.Infrared MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror WallResponse
open Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
attribute [local instance] Mirror.periodic_prob

namespace SideMirror
open Spatial
variable {g : GaugeGroup} {l : ℕ+} {T N w R : ℕ}
variable (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)

theorem gradient_block (h : l.val = 2*T) {f : C(Configuration g l,ℂ)}
    (v : ∀ U V, EqOn U V (front l T) → f U = f V)
    (σ : Equiv.Perm Axis) (y : Site l) (z : Offset l) (e : z.val = sites σ l (jump l R))
    (b : 0 < N) (q : 0 < w) (r : N*(w*R) ≤ T)
    (good : 4*(2*(rp ν β f f - rp ν β f (moved f z))) ≤
      (N:ℝ)*oddScore ν β (w*R) σ y T (gradient f z)) :
    2*(rp ν β f f - rp ν β f (moved f z)) ≤ ((N:ℝ)*(2*w))^2 *
      (2*(4*(rp ν β f f-rp ν β f (moved f z)) -
        (rp ν β f f-rp ν β f (moved f (twiceOffset z))))) := by
  have j (x : Offset l) : InSlab T (moved f x) :=
    fun _ _ c => v _ _ fun _ k => c (Or.inl (inside x k))
  have x : InSlab T f := fun _ _ c => v _ _ (c.mono subset_union_left)
  have d : InSlab T (moved (gradient f z) z) := by
    have eq : moved (gradient f z) z = moved f z - moved f (twiceOffset z) := by
      rw [← moved_twice]; rfl
    rw [eq]
    exact (j z).sub (j _)
  have k : rp ν β (gradient f z) (gradient f z) =
      2*(rp ν β f f-rp ν β f (moved f z)) := change_sq ν β f z
  obtain ⟨a,p,u,s⟩ := (block_best ν β (w*R) σ y T (gradient f z)).1
  have t := quadratic_odd ν β z σ y h e p u b q r (f := gradient f z) (x.sub (j z)) d
    (by rw [k,s]; exact good)
  have o := gradient_change ν β f z
  dsimp only at o
  rw [o,k] at t
  exact t

end SideMirror

abbrev SpaceAxis := {i : Axis // i ∈ side timeAxis}

variable {G : {g : GaugeGroup // g.IsSimple}}

namespace MatchedModel
open SideMirror
variable (M : MatchedModel G) (i : SpaceAxis)

def wallTable : Wall where
  total x := 2*M.unitLoss i.val x
  scores x w := by
    have := M.run.family.probability
    let C := M.run.family
    let b := x.2
    let m := M.data.periods b.1
    let R := (C.denominator b.2).val
    let T := half C b.2 m
    let F := SideMirror.gradient (M.singleInsertion b x.1) (M.gridStep b i.property 1)
    let σ := Equiv.swap timeAxis i.val
    exact {q | ∃ y, oddScore C.haar (C.beta b.2 m) (w*R) σ y T F = q}

theorem wall_exact (D ε : ℝ) (x : Box) :
    (M.wallTable i).captures D ε x ↔
      0 < M.unitLoss i.val x ∧ M.captured i.property D ε x := by
  constructor
  · rintro ⟨h,w,a,b,q,⟨y,rfl⟩,r⟩
    exact ⟨pos_of_mul_pos_right h (by norm_num : (0:ℝ) ≤ 2),w,a,b,y,r⟩
  rintro ⟨h,w,a,b,y,r⟩
  exact ⟨mul_pos (by norm_num : (0:ℝ) < 2) h,w,a,b,_,⟨y,rfl⟩,r⟩

theorem late_capture (D ε : ℝ) :
    (∃ᶠ x in late, (M.wallTable i).captures D ε x) ↔
      ∃ᶠ x in lateBoxes, M.captured i.property D ε x := by
  constructor
  · exact fun h => h.mono fun x t => ((M.wall_exact i D ε x).mp t).2
  intro h
  exact (h.and_eventually (M.unitLoss_pos i.property)).mono fun x t =>
    (M.wall_exact i D ε x).mpr ⟨t.2,t.1⟩

theorem wall_packing : WallVisibility.packing (M.wallTable i)
    (fun x => 2*M.unitBend i.val x) := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  have vis : ∀ᶠ x in lateBoxes, ∀ U V, EqOn U V
      (front _ (half M.run.family x.2.2 (M.data.periods x.2.1))) →
      M.singleInsertion x.2 x.1 U = M.singleInsertion x.2 x.1 V :=
    eventually_curry_iff.mpr (Eventually.of_forall M.single_visible)
  intro D _
  change ∀ᶠ x in lateBoxes, _
  filter_upwards [vis,M.bend_positive i.property,M.block_room 1 D] with x v j room
  refine ⟨mul_nonneg (by norm_num) j.le,?_⟩
  rintro N w b q u _ ⟨y,rfl⟩ g
  have eq : (2*((N*w:ℕ):ℝ))^2 ≤ D*stamp x.1 := by
    rw [Nat.cast_mul,mul_left_comm]
    exact u
  have r := room _ eq
  rw [one_mul,Nat.mul_assoc] at r
  have k := M.raw_formula x.2 i.property x.1 1
  have t := M.raw_formula x.2 i.property x.1 (2*1)
  rw [M.grid_twice] at t
  norm_num only [Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,mul_one] at k t
  change 4*(2*M.unitLoss i.val x) ≤ _ at g
  change 2*M.unitLoss i.val x ≤ _
  rw [unitLoss,k] at g
  rw [unitBend,unitLoss,k,t]
  exact gradient_block M.run.family.haar _ (even_period M.data.trajectory _ _) v
    (Equiv.swap timeAxis i.val) y _ (M.unit_grid _ i.property) b q r g

variable {C : ℝ}

theorem visibility_test (c : 0 < C) (h : ∃ᶠ x in late, WallVisibility.visible (M.wallTable i) C x) :
    M.ThreeReadings i.val (1/(25*C^2)) := by
  apply (WallVisibility.forces c (M.wall_packing i) h).mono
  intro x e
  change 1/(25*C^2)*(2*M.unitLoss i.val x) ≤ stamp x.1*(2*M.unitBend i.val x) at e
  linarith only [e]

theorem visibility_rate (c : 0 < C) (h : ∃ᶠ x in late, WallVisibility.visible (M.wallTable i) C x) :
    1/(135*C^2) ≤ M.energyRate := by
  rw [show 1/(135*C^2) = 5/27*(1/(25*C^2)) by ring]
  linarith only [M.three_bound i.property (M.visibility_test i c h)]

theorem visibility_gap (c : 0 < C) (h : ∃ᶠ x in late, WallVisibility.visible (M.wallTable i) C x) :
    0 < 1/(1080000000*C^2) ∧ Disjoint M.spectrum (Ioo 0 (1/(1080000000*C^2))) := by
  rw [show 1/(1080000000*C^2) = 1/(25*C^2)/43200000 by ring]
  exact M.three_gap i.property (by positivity) (M.visibility_test i c h)

end MatchedModel

def WilsonLocalization : Prop := oddWallLocalization (M := MatchedModel)
  (fun _ M => M.wallTable)

def WilsonVisibility : Prop :=
  ∀ G, ∃ M : MatchedModel G, ∃ i : SpaceAxis, ∃ C : ℝ, 0 < C ∧
    ∃ᶠ x in late, WallVisibility.visible (M.wallTable i) C x

theorem localization_iff : WilsonLocalization ↔
    ∀ G, ∃ M : MatchedModel G, ∃ i, ∃ a : i ∈ side timeAxis, ∃ D ε : ℝ,
      0 < D ∧ 0 < ε ∧ ∃ᶠ x in MatchedModel.lateBoxes, M.captured a D ε x := by
  constructor
  · intro h G
    obtain ⟨M,i,D,ε,d,p,r⟩ := h G
    exact ⟨M,i.val,i.property,D,ε,d,p,(M.late_capture i D ε).mp r⟩
  intro h G
  obtain ⟨M,i,a,D,ε,d,p,r⟩ := h G
  exact ⟨M,⟨i,a⟩,D,ε,d,p,(M.late_capture ⟨i,a⟩ D ε).mpr r⟩

theorem visibility_of_localization (h : WilsonLocalization) : WilsonVisibility := by
  intro G
  obtain ⟨M,i,D,ε,d,p,r⟩ := h G
  exact ⟨M,i,WallVisibility.constant D ε,WallVisibility.constant_pos d ε,
    r.mono (fun _ => WallVisibility.fixed d p)⟩

theorem matched_of_visibility (h : WilsonVisibility) : MatchedGap := by
  apply matched_gap_iff.mpr
  intro G
  obtain ⟨M,i,C,c,r⟩ := h G
  exact ⟨M,_,M.visibility_gap i c r⟩

theorem matched_of_localization (h : WilsonLocalization) : MatchedGap :=
  matched_of_visibility (visibility_of_localization h)

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.SideMirror.gradient_block
#print axioms WilsonPublicCheck.MatchedModel.wallTable
#print axioms WilsonPublicCheck.MatchedModel.wall_exact
#print axioms WilsonPublicCheck.MatchedModel.late_capture
#print axioms WilsonPublicCheck.MatchedModel.wall_packing
#print axioms WilsonPublicCheck.MatchedModel.visibility_test
#print axioms WilsonPublicCheck.MatchedModel.visibility_rate
#print axioms WilsonPublicCheck.MatchedModel.visibility_gap
#print axioms WilsonPublicCheck.WilsonLocalization
#print axioms WilsonPublicCheck.WilsonVisibility
#print axioms WilsonPublicCheck.localization_iff
#print axioms WilsonPublicCheck.visibility_of_localization
#print axioms WilsonPublicCheck.matched_of_visibility
#print axioms WilsonPublicCheck.matched_of_localization
