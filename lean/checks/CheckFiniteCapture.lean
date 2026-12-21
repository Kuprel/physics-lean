import checks.CheckWallScaleTest
import checks.CheckWallBox

/-!
# The full ordered U24 criterion using finite rational decisions

Fix an integer width multiplier and a positive rational fraction.
For each box all placements are tested on one grid. The grid,
error tolerances and samples are local to the box. Either acceptance
on one certified input or acceptance on every certified input gives
the same cofinal criterion. The universal version has inputs on
every sufficiently late box.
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

namespace SideMirror
variable {g : GaugeGroup} {l : ℕ+} (σ : Equiv.Perm Axis) (L T : ℕ)
  (F : C(Configuration g l,ℂ))

def checkBox (β ε : ℝ) (every : Bool) :=
  let S := fun y : Site l => commonLinks L (patch σ y L T)
  let f := fun y => oddPart L (F.comp (restore σ y g))
  if every then WallResolution.forced β ε S F f else WallResolution.detected β ε S F f

theorem checkBox_bounds (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    (β ε : ℝ) (e : Bool) (p : 0 < ε * rp ν β F F) :
    let test := checkBox σ L T F β ε e
    (test → ∃ y, ε * rp ν β F F < oddScore ν β L σ y T F) ∧
    ((∃ y, 2*(ε * rp ν β F F) ≤ oddScore ν β L σ y T F) → test) := by
  let S := fun y : Site l => commonLinks L (patch σ y L T)
  let f := fun y => oddPart L (F.comp (restore σ y g))
  have a := WallResolution.bounds ν β ε S F f
  have b := WallResolution.forced_detected ν β ε S F f p
  cases e
  · exact ⟨a.1,fun h => b (a.2 h)⟩
  exact ⟨fun h => a.1 (b h),a.2⟩

end SideMirror

namespace MatchedModel
open SideMirror
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G) (i : SpaceAxis)

def gridHit (k : ℕ) (ε : ℚ) (every : Bool) (x : Box) : Prop :=
  let C := M.run.family
  let b := x.2
  let m := M.data.periods b.1
  let L := prescribed k x.1 * (C.denominator b.2).val
  let T := half C b.2 m
  let F := SideMirror.gradient (M.singleInsertion b x.1) (M.gridStep b i.property 1)
  checkBox (Equiv.swap timeAxis i.val) L T F (C.beta b.2 m) ε every

variable {D ε : ℝ} {q : ℚ} {k : ℕ}

theorem grid_bounds (k : ℕ) (p : 0 < q) (every : Bool) :
    ∀ᶠ x in lateBoxes,
    let C := M.run.family
    let b := x.2
    let m := M.data.periods b.1
    let L := prescribed k x.1 * (C.denominator b.2).val
    let T := half C b.2 m
    let F := SideMirror.gradient (M.singleInsertion b x.1) (M.gridStep b i.property 1)
    let σ := Equiv.swap timeAxis i.val
    letI := C.probability
    let Q := fun y => oddScore C.haar (C.beta b.2 m) L σ y T F
    let W := (q:ℝ)*(2*M.unitLoss i.val x)
    (M.gridHit i k q every x → ∃ y, W < Q y) ∧
    ((∃ y, 2*W ≤ Q y) → M.gridHit i k q every x) := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  filter_upwards [M.unitLoss_pos i.property] with x a
  let C := M.run.family
  let m := M.data.periods x.2.1
  let F := SideMirror.gradient (M.singleInsertion x.2 x.1) (M.gridStep x.2 i.property 1)
  have l : rp C.haar (C.beta x.2.2 m) F F = 2 * M.unitLoss i.val x := by
    have e := M.raw_formula x.2 i.property x.1 1
    rw [Nat.cast_one] at e
    rw [unitLoss,e]
    exact change_sq _ _ _ _
  have p' : 0 < (q:ℝ) := by exact_mod_cast p
  have v := checkBox_bounds (Equiv.swap timeAxis i.val)
    (prescribed k x.1 * (C.denominator x.2.2).val) (half C x.2.2 m) F C.haar
    (C.beta x.2.2 m) q every (by rw [l]; positivity)
  rw [l] at v
  exact v

theorem grid_capture (u : 0 < k) (p : 0 < q) (every : Bool) :
    ∀ᶠ x in lateBoxes, M.gridHit i k q every x →
      M.captured i.property (64*(k:ℝ)^2) q x := by
  filter_upwards [M.grid_bounds i k p every] with x g
  intro h
  obtain ⟨y,l⟩ := g.1 h
  exact ⟨_,WallScale.positive u (stamp_pos _),(prescribed_budget k x.1).1,y,l.le⟩

theorem capture_grid (d : 0 < D) (p : 0 < q) (r : 2*(q:ℝ) ≤ ε) (every : Bool) :
    ∀ᶠ x in lateBoxes, M.captured i.property D ε x →
      M.gridHit i ⌈Real.sqrt D⌉₊ q every x := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  let k := ⌈Real.sqrt D⌉₊
  filter_upwards [M.grid_bounds i k p every,M.room_at k 2,M.unitLoss_pos i.property]
    with x h b a
  rintro ⟨w,_,e,y,g⟩
  let C := M.run.family
  let m := M.data.periods x.2.1
  let R := (C.denominator x.2.2).val
  let K := prescribed k x.1 * R
  let T := half C x.2.2 m
  let F := SideMirror.gradient (M.singleInsertion x.2 x.1) (M.gridStep x.2 i.property 1)
  have t : 2*K < (C.period m * C.denominator x.2.2).val := by
    have o := (C.period m * C.denominator x.2.2).property
    have u := even_period M.data.trajectory x.2.2 m
    change 2*K ≤ T at b
    change (C.period m * C.denominator x.2.2).val = 2*T at u
    have hp : 0 < 2*T := lt_of_lt_of_eq o u
    rw [u]
    exact lt_of_le_of_lt b (by omega)
  have size : w * R ≤ K := Nat.mul_le_mul_right _ (WallScale.covers d e)
  obtain ⟨y',s⟩ := score_increases (T := T) (Equiv.swap timeAxis i.val) y
    C.haar (C.beta x.2.2 m) t size F
  apply h.2
  refine ⟨y',le_trans ?_ (g.trans s)⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right r (by positivity)

end MatchedModel

def FiniteCapture (every : Bool) :=
  ∀ G, ∃ M : MatchedModel G, ∃ i : SpaceAxis, ∃ k : ℕ, 0 < k ∧
    ∃ q : ℚ, 0 < q ∧ ∃ᶠ x in late, M.gridHit i k q every x

theorem finite_capture_iff (every : Bool) : WilsonLocalization ↔ FiniteCapture every := by
  constructor
  · intro h G
    obtain ⟨M,i,D,ε,d,p,u⟩ := h G
    obtain ⟨q,b,v⟩ := exists_rat_btwn (half_pos p)
    have a : 0 < q := by exact_mod_cast b
    refine ⟨M,i,⌈Real.sqrt D⌉₊,Nat.ceil_pos.mpr (Real.sqrt_pos.mpr d),q,a,?_⟩
    exact (((M.late_capture i D ε).mp u).and_eventually
      (M.capture_grid i d a (by linarith) every)).mono fun _ e => e.2 e.1
  intro h G
  obtain ⟨M,i,k,b,q,p,u⟩ := h G
  exact ⟨M,i,64*(k:ℝ)^2,q,by positivity,by exact_mod_cast p,(M.late_capture i _ _).mpr
    ((u.and_eventually (M.grid_capture i b p every)).mono fun _ a => a.2 a.1)⟩

theorem matched_of_finite {e : Bool} (h : FiniteCapture e) : MatchedGap :=
  matched_of_localization ((finite_capture_iff e).mpr h)

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.SideMirror.checkBox
#print axioms WilsonPublicCheck.SideMirror.checkBox_bounds
#print axioms WilsonPublicCheck.MatchedModel.gridHit
#print axioms WilsonPublicCheck.MatchedModel.grid_bounds
#print axioms WilsonPublicCheck.MatchedModel.grid_capture
#print axioms WilsonPublicCheck.MatchedModel.capture_grid
#print axioms WilsonPublicCheck.FiniteCapture
#print axioms WilsonPublicCheck.finite_capture_iff
#print axioms WilsonPublicCheck.matched_of_finite
