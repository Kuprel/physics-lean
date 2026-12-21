import checks.CheckWallPlacement
import math.WallDetection

/-!
# Three ordinary overlaps before any limit

Use copies at distances zero, one width, and two widths.
All moments here are ordinary Wilson moments of the detector
and a single translate of the undifferenced energy insertion.
-/
namespace WilsonPublicCheck.SideMirror
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

open WallResponse Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace Spatial
attribute [local instance] Mirror.periodic_prob
open WallDifferences

variable {g : GaugeGroup} {l : ℕ+} {T W K N : ℕ} {a f : C(Configuration g l,ℂ)}
  (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
  (z : Offset l) {ε : ℝ}

def wideScore (W : ℕ) (f a : C(Configuration g l,ℂ)) : ℝ :=
  let μ := wilsonLaw g l β ν
  let g₁ := fun i => moment μ (moved f z) (copiesAt z a i)
  2 * cross g₁ W W 0 - moment μ a a

omit [IsProbabilityMeasure ν] [ν.IsHaarMeasure] in
theorem wide_formula (W : ℕ) (f a : C(Configuration g l,ℂ)) :
    let μ := wilsonLaw g l β ν
    let g₁ := fun i => moment μ (moved f z) (copiesAt z a i)
    wideScore ν β z W f a = 2*(2*g₁ W - g₁ 0 - g₁ (2*W)) - moment μ a a := by
  dsimp only [wideScore,cross,rise,zero_add,two_mul W]
  ring

omit [IsProbabilityMeasure ν] [ν.IsHaarMeasure] in
theorem wide_read (h : l.val = 2*T) (u : OnWalls T a)
    (W : ℕ) (f : C(Configuration g l,ℂ)) :
    wideScore ν β z W f a = 2*cross (observe ν β z f a) W W 0 - rp ν β a a := by
  have e (j : ℕ) : moment (wilsonLaw g l β ν) (moved f z) (copiesAt z a j) =
      observe ν β z f a j := wall_rp ν β h (copies_wall z u _) _
  simp only [wideScore,e,wall_rp ν β h u a]

theorem wide_place (h : l.val = 2*T) (u : OnWalls T a)
    (W : ℕ) (f : C(Configuration g l,ℂ)) (i : ℕ) (r : ℝ) :
    wideScore ν β z W f (r • copiesAt z a i) =
      2*r * cross (observe ν β z f a) W W i - r^2*rp ν β a a := by
  have b : OnWalls T (r • copiesAt z a i) :=
    fun U V k => congrArg (r • ·) (copies_wall z u i U V k)
  rw [wide_read ν β z h b]
  have k := copies_square ν β z a i
  unfold rp at k
  simp only [cross,rise,observe,scaled_copies,copies_chain,rp,scale_left,scale_right,k,
    Nat.zero_add,Nat.add_zero,Nat.add_assoc]
  ring

end
end WilsonPublicCheck.SideMirror

#print axioms WilsonPublicCheck.SideMirror.wideScore
#print axioms WilsonPublicCheck.SideMirror.wide_formula
#print axioms WilsonPublicCheck.SideMirror.wide_read
#print axioms WilsonPublicCheck.SideMirror.wide_place
