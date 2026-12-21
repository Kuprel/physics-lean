import checks.CheckWallWideScore
import math.WallCoarse

/-!
# The second gradient bounds every three-point score

A loss of W to the fourth power is explicit and uniform in
the detector, its support and the box.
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

theorem wide_cost (h : l.val = 2*T) (v : InSlab T f) (u : OnWalls T a) (p : 0 < W) :
    wideScore ν β z W f a ≤ (W:ℝ)^4 *
      rp ν β (gradient (gradient f z) z) (gradient (gradient f z) z) := by
  let G := gradient (gradient f z) z
  have v₁ : InSlab T (gradient f z) := v.sub (half_move z v)
  have v₂ : InSlab T G := v₁.sub (half_move z v₁)
  rw [wide_read ν β z h u,sub_le_iff_le_add]
  apply double_cross p
  intro j
  have t := mixed_cost ν β z h v₂ u (r:=1) (s:=(W:ℝ)^2) (X:=(W:ℝ)^4*rp ν β G G)
    (by norm_num) (by rw [← pow_mul]; simp) (j+1)
  rw [one_mul] at t
  have r := second_reading ν β z f a j
  rw [cross]
  dsimp only [G] at t
  rw [← r] at t
  linarith only [(abs_le.mp t).1]

end
end WilsonPublicCheck.SideMirror

#print axioms WilsonPublicCheck.SideMirror.wide_cost
