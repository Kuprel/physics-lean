import checks.CheckSlabRaw
import checks.CheckWallUnsigned
import checks.CheckWallScaleTest

/-!
# A restriction on the measured Wilson profile

Every predictor meeting the fixed accuracy forces the same
inequality, independent of its location and of its exact width.
The available room may depend on the chosen difference order.
-/
namespace WilsonPublicCheck.MatchedModel
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

open WallResponse Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace Spatial
attribute [local instance] Mirror.periodic_prob
open SideMirror UnsolvedTargets.Infrared SlabDifference SlabReflection
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G) (i : SpaceAxis)

def boxProfile (k : ℕ) (x : Box) :=
  SlabDifference.measured (spanAt k (stamp x.1)) (fun d => M.rawReading x.2 x.1 i.val d)

theorem box_formula (x : Box) {k : ℕ} (p : 0 < k) :
    let C := M.run.family
    let z := M.gridStep x.2 i.property 1
    let F := SideMirror.gradient (M.singleInsertion x.2 x.1) z
    correlation z C.haar (C.beta x.2.2 (M.data.periods x.2.1))
      (spanAt k (stamp x.1)) F = M.boxProfile i k x := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  have u : 0 < spanAt k (stamp x.1) :=
    Nat.mul_pos (by decide : 0 < 2) (WallScale.positive p (stamp_pos _))
  dsimp only
  rw [correlation_eq _ _ _ _ u,boxProfile]
  apply congrArg (SlabDifference.measured _)
  funext j
  rw [M.grid_copies,M.raw_formula x.2 i.property]

theorem profile_bound {D : ℝ} {k : ℕ} (d : 0 < D) (cover : ⌈Real.sqrt D⌉₊ ≤ k) (n : ℕ) :
    ∀ᶠ x in lateBoxes, M.unrestricted i D (1-tolerance n^2) x →
      |diff (2*n) (M.boxProfile i k x) 0| ≤
        25*(((spanAt k (stamp x.1)+1:ℕ):ℝ)^2*(2*M.unitLoss i.val x)) := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  have p : 0 < k := lt_of_lt_of_le (Nat.ceil_pos.mpr (Real.sqrt_pos.mpr d)) cover
  have vis : ∀ᶠ x in lateBoxes, ∀ U V, EqOn U V
      (front _ (half M.run.family x.2.2 (M.data.periods x.2.1))) →
      M.singleInsertion x.2 x.1 U = M.singleInsertion x.2 x.1 V :=
    eventually_curry_iff.mpr (Eventually.of_forall M.single_visible)
  filter_upwards [M.room_at k (4*extent n),vis] with x room u
  rintro ⟨w,_,wh,y,a,read,g⟩
  let C := M.run.family
  let m := M.data.periods x.2.1
  let T := half C x.2.2 m
  let R := (C.denominator x.2.2).val
  let L := spanAt k (stamp x.1)
  let σ := Equiv.swap timeAxis i.val
  let f := M.singleInsertion x.2 x.1
  let z := M.gridStep x.2 i.property 1
  let F := SideMirror.gradient f z
  let P := rp C.haar (C.beta x.2.2 m) (l := C.period m * C.denominator x.2.2)
  have ht := even_period M.data.trajectory x.2.2 m
  have v : P F F = 2 * M.unitLoss i.val x := by
    have e := M.raw_formula x.2 i.property x.1 1
    rw [Nat.cast_one] at e
    rw [unitLoss,e]
    exact change_sq _ _ _ _
  have vf : InSlab T f := fun _ _ t => u _ _ (t.mono subset_union_left)
  have vz : InSlab T (moved f z) := fun _ _ t => u _ _ fun _ r => t (Or.inl (inside z r))
  obtain ⟨s,b⟩ := (patch_mem σ y).mp read
  have size : w ≤ prescribed k x.1 :=
    (WallScale.covers d wh).trans (Nat.mul_le_mul_right _ cover)
  have a₀ : InSlab (L*R) a := by
    apply SlabReflection.extend _ s
    change 2*(w*R) ≤ 2*prescribed k x.1*R
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ size)
  have room' : extent n * (2*(L*R)) ≤ T := by
    change extent n * (2*(2*prescribed k x.1*R)) ≤ T
    rw [show extent n * (2*(2*prescribed k x.1*R)) =
      4*extent n*(prescribed k x.1*R) by ring]
    exact room
  rw [← M.box_formula i x p,← v]
  apply prediction σ y z C.haar (C.beta x.2.2 m) (M.unit_grid _ i.property)
    ht (show InSlab T F from vf.sub vz) a₀ b room'
  exact (congrArg (fun c => (1-tolerance n^2)*c) v).le.trans g

end
end WilsonPublicCheck.MatchedModel

#print axioms WilsonPublicCheck.MatchedModel.boxProfile
#print axioms WilsonPublicCheck.MatchedModel.box_formula
#print axioms WilsonPublicCheck.MatchedModel.profile_bound
