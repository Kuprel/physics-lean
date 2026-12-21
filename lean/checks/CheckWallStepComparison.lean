import checks.CheckWallDisplacementBound
import math.WallUnitLimit

/-!
# Single-step and integrated autocorrelations in one box

The measured table contains only losses of the original insertion.
Differences of that table are actual time reflection pairings of its
gradients.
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

open SlabReflection WallGradient
variable {g : GaugeGroup} {l : ℕ+} {T : ℕ}
  (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
  (z : Offset l) (f : C(Configuration g l,ℂ))

def tableLoss (j : ℕ) := rp ν β f f - rp ν β f (copiesAt z f j)

theorem read_sum {N d : ℕ} (p : N ≤ d) :
    rp ν β (collect z N (gradient f z)) (copiesAt z (collect z N (gradient f z)) d) =
      traceDiff (tableLoss ν β z f) d N := by
  rw [collect_gradient]
  apply (long_pair z ν β f p).trans
  dsimp only [traceDiff,tableLoss]
  ring

theorem read_unit {d : ℕ} (p : 0 < d) :
    rp ν β (gradient f z) (copiesAt z (gradient f z) d) =
      traceDiff (tableLoss ν β z f) d 1 := by
  have a := read_sum ν β z f (show 1 ≤ d from p)
  rw [collect_gradient] at a
  exact a

theorem read_size :
    rp ν β (gradient f z) (gradient f z) = 2*tableLoss ν β z f 1 :=
  change_sq ν β f z

theorem read_bend :
    rp ν β (gradient (gradient f z) z) (gradient (gradient f z) z) =
      2*(4*tableLoss ν β z f 1-tableLoss ν β z f 2) := by
  have k := gradient_change ν β f z
  dsimp only at k
  have w : copiesAt z f 2 = moved f (twiceOffset z) := by rw [← moved_twice]; rfl
  rw [tableLoss,tableLoss,w]
  apply Eq.trans _ k
  let F := gradient f z
  change rp ν β (F-moved F z) (F-moved F z) = rp ν β (moved F z-F) (moved F z-F)
  unfold rp
  simp only [sub_left,sub_right]
  ring

theorem read_controlled (h : l.val = 2*T) (u : InSlab T f) :
    Controlled (2*(4*tableLoss ν β z f 1-tableLoss ν β z f 2))
      (2*tableLoss ν β z f 1) (tableLoss ν β z f) := by
  intro d k p b η a r
  rw [← read_bend,← read_size] at r
  have t := window_error (f:=gradient f z) ν β z h (u.sub (half_move z u) : InSlab T (gradient f z)) a r d
  rwa [read_unit ν β z f (p.trans_le b),read_sum ν β z f b,read_size] at t

end
end WilsonPublicCheck.SideMirror

#print axioms WilsonPublicCheck.SideMirror.tableLoss
#print axioms WilsonPublicCheck.SideMirror.read_sum
#print axioms WilsonPublicCheck.SideMirror.read_unit
#print axioms WilsonPublicCheck.SideMirror.read_size
#print axioms WilsonPublicCheck.SideMirror.read_bend
#print axioms WilsonPublicCheck.SideMirror.read_controlled
