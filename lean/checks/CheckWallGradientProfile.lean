import checks.CheckWallStepComparison
import checks.CheckSlabScales
import math.CreutzLimit

/-!
# The diffusive profile of a Wilson energy gradient

Assume the matched energy rate is positive. At any positive fixed
distance in diffusion units, the normalized gradient autocorrelation
has a limit through all three filters. No wall localization is assumed.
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

open WallGradient

def losses (x : Box) (j : ℕ) := M.rawReading x.2 x.1 i.val j

theorem losses_eq (x : Box) :
    let C := M.run.family
    M.losses i x = tableLoss C.haar (C.beta x.2.2 (M.data.periods x.2.1))
      (M.gridStep x.2 i.property 1) (M.singleInsertion x.2 x.1) := by
  funext j
  rw [losses,tableLoss,M.grid_copies,M.raw_formula x.2 i.property]

theorem losses_controlled :
    ∀ᶠ x in lateBoxes, Controlled (2*M.unitBend i.val x) (2*M.unitLoss i.val x)
      (M.losses i x) := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  refine eventually_curry_iff.mpr (Eventually.of_forall fun n => ?_)
  filter_upwards [M.single_visible n] with b e
  let x : Box := (n,b)
  have r : M.unitLoss i.val x = M.losses i x 1 := by simp [unitLoss,losses]
  have s : M.unitBend i.val x = 4*M.losses i x 1-M.losses i x 2 := by
    rw [unitBend,r]; simp [losses]
  change Controlled (2*M.unitBend i.val x) (2*M.unitLoss i.val x) (M.losses i x)
  rw [s,r,M.losses_eq]
  exact read_controlled _ _ _ _ (even_period M.data.trajectory _ _)
    (fun _ _ z => e _ _ (z.mono subset_union_left))

theorem gradient_data (b : 0 < M.energyRate) :
    WallGradient.Data lateBoxes Prod.fst stamp M.energyRate
      (fun x => M.radialData.Y (stamp x.1)) (fun x => 2*M.unitLoss i.val x)
      (fun x => 2*M.unitBend i.val x) (M.losses i) := by
  refine ⟨?_,stamp_limit,stamp_pos,b,fun x => M.radialData.pos _ (stamp_pos x.1),
    (M.unitLoss_pos i.property).mono fun _ q => mul_pos (by norm_num) q,?_,?_,?_⟩
  · exact tendsto_atTop.2 fun k => eventually_curry_iff.mpr
      ((eventually_ge_atTop k).mono fun _ e => Eventually.of_forall fun _ => e)
  · have v := (M.unit_ratio i).const_mul 2
    rw [show 2*(7/6*M.energyRate)=7/3*M.energyRate by ring] at v
    refine Theory.Creutz.iterated (m:=latticeLimit) (f:=fun n x =>
      stamp n*(2*M.unitLoss i.val (n,x))/M.radialData.Y (stamp n)) ?_ v
    filter_upwards with n
    have a := (((M.raw_limit i.property n 1).const_mul 2).const_mul (stamp n)).div_const
      (M.radialData.Y (stamp n))
    rw [mul_left_comm _ 2, mul_div_assoc] at a
    exact a
  · apply (M.three_limit i.property).congr
    intro x
    rw [mul_left_comm,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  intro d s a
  have v := M.spatial_ratio i (a.square b stamp_pos)
  rw [show M.energyRate*(s^2/M.energyRate) = s^2 by field_simp] at v
  exact Theory.Creutz.iterated (m:=latticeLimit) (f:=fun n x =>
    M.losses i (n,x) (d n)/M.radialData.Y (stamp n))
    (Eventually.of_forall fun n => (M.raw_limit i.property n (d n)).div_const _) v

def gradientCurve (x : Box) (k : ℕ) :=
  unitValue (M.losses i x) (2*M.unitLoss i.val x) k

theorem gradient_profile (b : 0 < M.energyRate) {s : ℝ} (p : 0 < s) {d : ℕ → ℕ}
    (a : Length stamp M.energyRate d s) :
    Tendsto (fun x => M.gradientCurve i x (d x.1)) lateBoxes (𝓝 (WallGradient.signal s)) :=
  (M.gradient_data i b).unit (M.losses_controlled i) a p

end
end WilsonPublicCheck.MatchedModel

#print axioms WilsonPublicCheck.MatchedModel.losses
#print axioms WilsonPublicCheck.MatchedModel.losses_eq
#print axioms WilsonPublicCheck.MatchedModel.losses_controlled
#print axioms WilsonPublicCheck.MatchedModel.gradient_data
#print axioms WilsonPublicCheck.MatchedModel.gradientCurve
#print axioms WilsonPublicCheck.MatchedModel.gradient_profile
