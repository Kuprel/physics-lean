import checks.CheckSlabPrediction
import checks.CheckWallStrideWilson
import math.SlabDistances

/-!
# An exact reading for sums of translated gradients

Only three values of the original two-point loss enter each
autocorrelation of the integrated gradient.
-/
namespace WilsonPublicCheck.SlabReflection
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

open WallResponse Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace Spatial
attribute [local instance] Mirror.periodic_prob
open SideMirror SlabDifference

variable {g : GaugeGroup} {l : ℕ+} {L N d : ℕ} (z : Offset l)
  (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
  (f : C(Configuration g l,ℂ))

theorem twice_shifted (a b : ℕ) :
    copiesAt z (copiesAt z f a) b = copiesAt z f (a+b) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg (fun x => moved x z) ih

theorem long_pair (q : N ≤ d) :
    let P := fun u v : C(Configuration g l,ℂ) => rp ν β u v
    let c := fun j => P f (copiesAt z f j)
    let G := f - copiesAt z f N
    P G (copiesAt z G d) = 2*c d - c (d-N) - c (d+N) := by
  dsimp only
  have flip (u v : C(Configuration g l,ℂ)) :
      rp ν β u v = rp ν β v u := reflect_swap ν l β _ _
  have e (k : ℕ) : rp ν β (copiesAt z f N) (copiesAt z f (k+N)) =
      rp ν β f (copiesAt z f k) := by
    rw [flip,shift_pair,flip]
  have t := e (d-N)
  rw [Nat.sub_add_cancel q] at t
  rw [SideMirror.copies_sub,twice_shifted,Nat.add_comm N d]
  unfold rp at *
  rw [sub_left,sub_right,sub_right,t,e]
  ring

theorem correlation_eq (p : 0 < L) :
    correlation z ν β L (SideMirror.gradient f z) =
    SlabDifference.measured L (fun j => rp ν β f f - rp ν β f (copiesAt z f j)) := by
  funext j
  unfold correlation SlabDifference.measured SlabDifference.separation
  rw [collect_gradient]
  refine (long_pair z ν β f (apart p j)).trans ?_
  simp only [SlabDifference.separation]
  ring

end
end WilsonPublicCheck.SlabReflection

#print axioms WilsonPublicCheck.SlabReflection.twice_shifted
#print axioms WilsonPublicCheck.SlabReflection.long_pair
#print axioms WilsonPublicCheck.SlabReflection.correlation_eq
