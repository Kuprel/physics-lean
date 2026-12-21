import checks.CheckWallDistances
import math.SlabDistances
import math.SlabProfile
import checks.CheckSlabCovariance

/-!
# Continuum limits of the two normalizations

At a varying distance use the spatial diffusion profile. For a single
step use the small-distance curvature estimate. Both are normalized
by the same centered time-axis two-point function.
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

open WilsonInvariant WilsonInvariant.Data

theorem spatial_ratio {S : ℕ → ℕ} {d : ℝ}
    (h : Tendsto (fun n => (S n:ℝ)^2/stamp n) atTop (𝓝 d)) :
    Tendsto (fun n => M.rawLoss i.val n (S n) / M.radialData.Y (stamp n))
      atTop (𝓝 (1-shape (M.energyRate*d))) := by
  have a := Quartic.shifted_limit M.data.density_balance M.data.density_positive
    M.data.density_anti M.density_limit (fun _ p => M.density_above p) M.covariant_density
    (S:=fun n => (S n:ℝ)) stamp_limit h i.property (le_refl 0)
  simp only [add_zero,mul_zero,Real.exp_zero,mul_one] at a
  apply (a.const_sub 1).congr
  intro n
  have b := Quartic.radial_response M.data.density_balance M.data.density_positive
    M.data.density_anti M.density_limit (fun _ p => M.density_above p)
    M.covariant_density i.property (stamp_pos n) (S n)
  change _ - M.plateau = M.radialData.response (stamp n) (S n) at b
  rw [M.raw_radial i.property,← b,sub_div (M.radialData.Y (stamp n)),div_self (M.radialData.pos _ (stamp_pos n)).ne']
  rfl

theorem unit_ratio :
    Tendsto (fun n => stamp n*M.rawLoss i.val n 1 / M.radialData.Y (stamp n))
      atTop (𝓝 (7/6*M.energyRate)) := by
  have j := M.radialData.scaled_side_limit M.second_strict M.bendRate_anti
    (fun _ p => M.bendRate_lower p) M.energyRate_nonneg stamp_limit M.bendRate_limit
    (S:=fun _ => 1) (Eventually.of_forall fun _ => zero_lt_one)
    (tendsto_const_nhds.div_atTop stamp_limit)
  apply (j.mul (M.radialData.slope_limit.comp stamp_limit)).congr
  intro n
  have p := stamp_pos n
  have q := M.radialData.x_positive M.second_strict M.bendRate_anti p
  have y := M.radialData.pos _ p
  simp only [Function.comp_apply,scaledSide,radialQ,M.raw_radial i.property]
  field_simp

end
end WilsonPublicCheck.MatchedModel

#print axioms WilsonPublicCheck.MatchedModel.spatial_ratio
#print axioms WilsonPublicCheck.MatchedModel.unit_ratio
