import checks.CheckWallArrayGain
import checks.CheckWallFrontier

/-!
# The width-dependent score is sufficient for U24

Fix any B greater than 27m/5, where m is the limiting energy rate.
On all late boxes, the variable score W V/(C√t) implies a fixed
fraction min(1/8, 1/(32BC²)) in width at most C√t. This works even
if the original fraction tends to zero. No positive rate assumption
enters the amplification.
-/
namespace WilsonPublicCheck
noncomputable section
set_option autoImplicit false
open Theory UnsolvedTargets UnsolvedTargets.Infrared MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror WallResponse
open Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace Spatial
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
attribute [local instance] Mirror.periodic_prob

namespace MatchedModel
open SideMirror
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G) (i : SpaceAxis)
variable {B C : ℝ}

theorem bend_upper (b : 27/5*M.energyRate < B) :
    ∀ᶠ x in lateBoxes, stamp x.1*(2*M.unitBend i.val x) ≤ B*(2*M.unitLoss i.val x) := by
  filter_upwards [M.unitLoss_pos i.property,(M.three_limit i.property).eventually
    (gt_mem_nhds b)] with x p h
  linarith only [(div_lt_iff₀ p).mp h]

theorem amplify (b : 27/5*M.energyRate < B) (c : 0 < C) :
    ∀ᶠ x in late, WallVisibility.visible (M.wallTable i) C x →
      (M.wallTable i).captures (C^2) (WallGain.fraction B C) x := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  have p : 0 < B := by linarith only [b,M.energyRate_nonneg]
  have vis : ∀ᶠ x in lateBoxes, ∀ U V, EqOn U V
      (front _ (half M.run.family x.2.2 (M.data.periods x.2.1))) →
      M.singleInsertion x.2 x.1 U = M.singleInsertion x.2 x.1 V :=
    eventually_curry_iff.mpr (Eventually.of_forall M.single_visible)
  change ∀ᶠ x in lateBoxes, _
  filter_upwards [M.bend_upper i b,vis,M.block_room 2 (C^2)] with x u r room
  rintro ⟨v,w,q,d,s,⟨y,eq⟩,a⟩
  subst s
  rcases WallGain.enough p c (stamp_pos x.1) v (by positivity : 0 < 2*(w:ℝ)) u a
    with s|⟨N,n,h,k⟩
  · have m := pow_le_pow_left₀ (by positivity) d 2
    rw [mul_pow C,Real.sq_sqrt (WallVisibility.positive x).le] at m
    exact ⟨v,w,q,m,_,⟨y,rfl⟩,s⟩
  have h' : (2*((N*w:ℕ):ℝ))^2 ≤ C^2*stamp x.1 := by
    rw [Nat.cast_mul,mul_left_comm]
    exact h
  refine ⟨v,N*w,mul_pos n q,h',_,⟨y,rfl⟩,?_⟩
  let L := M.run.family
  let m := M.data.periods x.2.1
  let R := (L.denominator x.2.2).val
  let T := half L x.2.2 m
  let z := M.gridStep x.2 i.property 1
  let f := M.singleInsertion x.2 x.1
  let F := SideMirror.gradient f z
  let σ := Equiv.swap timeAxis i.val
  let P := rp L.haar (L.beta x.2.2 m) (l := L.period m * L.denominator x.2.2)
  have ht := even_period M.data.trajectory x.2.2 m
  have len : 2*(N*(w*R)) ≤ T := by
    rw [← Nat.mul_assoc N]
    exact room _ h'
  have small : 2*(N*(w*R)) < (L.period m * L.denominator x.2.2).val := by
    change (L.period m * L.denominator x.2.2).val = 2*T at ht
    have hp : 0 < 2*T := lt_of_lt_of_eq (L.period m * L.denominator x.2.2).property ht
    rw [ht]
    exact lt_of_le_of_lt len (by omega)
  have vf : InSlab T f := fun _ _ t => r _ _ (t.mono subset_union_left)
  have vz (o : Offset _) : InSlab T (moved f o) :=
    fun _ _ t => r _ _ fun _ j => t (Or.inl (inside o j))
  have j : InSlab T (moved F z) := by
    have t : moved F z = moved f z - moved f (twiceOffset z) := by
      rw [← moved_twice]; rfl
    rw [t]
    exact (vz z).sub (vz _)
  have drift : P (moved F z-F) (moved F z-F) = 2*M.unitBend i.val x := by
    have z1 := M.raw_formula x.2 i.property x.1 1
    have z2 := M.raw_formula x.2 i.property x.1 (2*1)
    rw [M.grid_twice] at z2
    norm_num only [Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,mul_one] at z1 z2
    rw [unitBend,unitLoss,z1,z2]
    exact gradient_change _ _ _ _
  have g := odd_gain L.haar (L.beta x.2.2 m) z σ y ht (M.unit_grid x.2 i.property)
    n q (by omega : N*(w*R) ≤ T) small (vf.sub (vz z)) j
  rw [← drift] at k
  exact le_of_mul_le_mul_left (le_of_add_le_add_right (k.trans g)) (by norm_num : (0:ℝ) < 2)

theorem fixed_fraction (c : 0 < C) (h : ∃ᶠ x in late, WallVisibility.visible (M.wallTable i) C x) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ x in late, (M.wallTable i).captures (C^2) ε x := by
  let B := 27/5*M.energyRate + 1
  have b : 27/5*M.energyRate < B := lt_add_one _
  have p : 0 < B := by linarith only [b,M.energyRate_nonneg]
  exact ⟨_,WallGain.fraction_pos p c,(h.and_eventually (M.amplify i b c)).mono fun _ a => a.2 a.1⟩

end MatchedModel

theorem localization_of_visibility (h : WilsonVisibility) : WilsonLocalization := by
  intro G
  obtain ⟨M,i,C,c,v⟩ := h G
  obtain ⟨ε,e,a⟩ := M.fixed_fraction i c v
  exact ⟨M,i,C^2,ε,by positivity,e,a⟩

theorem visibility_iff : WilsonVisibility ↔ WilsonLocalization :=
  ⟨localization_of_visibility,visibility_of_localization⟩

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.bend_upper
#print axioms WilsonPublicCheck.MatchedModel.amplify
#print axioms WilsonPublicCheck.MatchedModel.fixed_fraction
#print axioms WilsonPublicCheck.localization_of_visibility
#print axioms WilsonPublicCheck.visibility_iff
