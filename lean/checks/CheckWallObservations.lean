import checks.CheckWallStepComparison
import math.WallDifferences

/-!
# Ordinary energy readings on a translated wall

The first difference pairs with the energy gradient. A second
unit difference pairs with its gradient. Reflection positivity
bounds both by one common detector cost.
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

def observe (f a : C(Configuration g l,ℂ)) (j : ℕ) :=
  rp ν β (copiesAt z a j) (moved f z)

theorem rise_reading (f a : C(Configuration g l,ℂ)) (j : ℕ) :
    rise (observe ν β z f a) 1 j = rp ν β (copiesAt z a j) (gradient f z) := by
  rw [rise,observe,observe,copiesAt,moved_pair]
  unfold gradient rp
  rw [sub_right]

theorem second_reading (f a : C(Configuration g l,ℂ)) (j : ℕ) :
    rise (observe ν β z f a) 1 (j+1) - rise (observe ν β z f a) 1 j =
      rp ν β (copiesAt z a (j+1)) (gradient (gradient f z) z) := by
  rw [rise_reading,rise_reading]
  let F := gradient f z
  change rp ν β (moved (copiesAt z a j) z) F - rp ν β (copiesAt z a j) F =
    rp ν β (moved (copiesAt z a j) z) (F-moved F z)
  rw [show rp ν β (copiesAt z a j) F = _ from (moved_pair ν β z (copiesAt z a j) F).symm]
  unfold rp
  rw [sub_right]

theorem mixed_cost (h : l.val = 2*T) (v : InSlab T f) (u : OnWalls T a)
    {r s X : ℝ} (p : 0 < r) (q : s^2*rp ν β f f ≤ r^2*X) (i : ℕ) :
    |2*s*rp ν β (copiesAt z a i) f| ≤ r*(X+rp ν β a a) := by
  have b (t : ℝ) := cross_at_most ν β h (in_scale v t)
    (in_scale (in_half (copies_wall z u i)) r)
  have k := copies_square ν β z a i
  unfold rp at *
  simp only [scale_left,scale_right,k] at b
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left _ p
    linarith only [b (-s),q]
  apply le_of_mul_le_mul_left _ p
  linarith only [b s,q]

end
end WilsonPublicCheck.SideMirror

#print axioms WilsonPublicCheck.SideMirror.observe
#print axioms WilsonPublicCheck.SideMirror.rise_reading
#print axioms WilsonPublicCheck.SideMirror.second_reading
#print axioms WilsonPublicCheck.SideMirror.mixed_cost
