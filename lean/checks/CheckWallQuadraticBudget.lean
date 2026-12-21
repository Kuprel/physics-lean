import checks.CheckWallExcess
import checks.CheckWallWideCost

/-!
# A quadratic bound for ordinary overlaps

For an excess score δ the energy rate m has to satisfy
δ ≤ (1008/5) k^4 m^2. The argument uses the second unit gradient,
without converting a score into an odd projection first.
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
open WallDifferences

open SideMirror UnsolvedTargets UnsolvedTargets.Infrared
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G) (i : SpaceAxis)
variable {k N : ℕ} {ε : ℝ}

theorem ordinary_ceiling (p : 0 < k) :
    ∀ᶠ x in lateBoxes, ∀ y, M.ordinary i k x y →
      y ≤ ((2*prescribed k x.1:ℕ):ℝ)^4*(2*M.unitBend i.val x) := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  refine eventually_curry_iff.mpr (Eventually.of_forall fun n => ?_)
  filter_upwards [M.single_visible n] with b v
  let x : Box := (n,b)
  rintro y ⟨z,g,u,q⟩
  have s : InSlab (half M.run.family b.2 (M.data.periods b.1)) (M.singleInsertion b n) :=
    fun U V e => v U V (e.mono subset_union_left)
  have w := Nat.mul_pos (show 0 < 2 by decide) (WallScale.positive p (stamp_pos n))
  refine q.trans ((wide_cost _ _ _ (even_period M.data.trajectory b.2 _) s
    ((patch_mem _ z).mp u).2 w).trans_eq ?_)
  exact congrArg (fun a => ((2*prescribed k n:ℕ):ℝ)^4*a) (M.gradient_units i x).2

theorem quadratic_limit (k : ℕ) :
    Tendsto (fun x : Box => ((2*prescribed k x.1:ℕ):ℝ)^4*(2*M.unitBend i.val x) /
      M.excess (stamp x.1)) lateBoxes (𝓝 (1008/5*(k:ℝ)^4*M.energyRate^2)) := by
  have d : Tendsto (Prod.fst : Box → ℕ) lateBoxes atTop :=
    tendsto_atTop.2 fun a => eventually_curry_iff.mpr
      ((eventually_ge_atTop a).mono fun _ e => Eventually.of_forall fun _ => e)
  have t := ((M.normalized_limit i k).mul ((prescribed_limit k).comp d)).mul
    (M.three_limit i.property)
  rw [show 28/3*(k:ℝ)^2*M.energyRate*(4*(k:ℝ)^2)*(27/5*M.energyRate) =
    1008/5*(k:ℝ)^4*M.energyRate^2 by ring] at t
  apply t.congr'
  filter_upwards [M.unitLoss_pos i.property] with x b
  have a := stamp_pos x.1
  have u := M.excess_pos a
  dsimp only [Function.comp_apply]
  field_simp

theorem score_budget (p : 0 < k) (h : ∃ᶠ x in lateBoxes, M.excessTest i k ε x) :
    ε ≤ 1008/5*(k:ℝ)^4*M.energyRate^2 := by
  apply le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds (M.quadratic_limit i k)
  exact (h.and_eventually (M.ordinary_ceiling i p)).mono fun x g =>
    (le_div_iff₀ (M.excess_pos (stamp_pos x.1))).mpr (g.2 _ g.1)

end
end WilsonPublicCheck.MatchedModel

#print axioms WilsonPublicCheck.MatchedModel.ordinary_ceiling
#print axioms WilsonPublicCheck.MatchedModel.quadratic_limit
#print axioms WilsonPublicCheck.MatchedModel.score_budget
