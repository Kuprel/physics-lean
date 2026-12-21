import checks.CheckWallCurvature

/-!
# Energy excess as the reference size

Multiply the unit gradient norm by the square of the prescribed
width. In units of the continuum energy correlator above its plateau
the limit is (28/3) times k squared times the energy rate. This also
holds at rate zero.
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

open SideMirror UnsolvedTargets UnsolvedTargets.Infrared
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G) (i : SpaceAxis)
variable {k N : ℕ} {ε : ℝ}

open WallGradient

theorem prescribed_limit (k : ℕ) :
    Tendsto (fun n => ((2*prescribed k n:ℕ):ℝ)^2/stamp n) atTop (𝓝 (4*(k:ℝ)^2)) := by
  have a := (walk_length (m:=1) stamp_limit (show 0 ≤ (2:ℝ) by norm_num)).square
    (by norm_num) stamp_pos
  have b := a.const_mul ((k:ℝ)^2)
  rw [show (k:ℝ)^2*(2^2/1) = 4*(k:ℝ)^2 by ring] at b
  refine b.congr fun n => ?_
  simp only [walk,steps,Real.sqrt_one,div_one,show (2:ℝ)/2=1 by norm_num,one_mul,
    prescribed,WallScale.width,Nat.cast_mul]
  ring

theorem normalized_limit (k : ℕ) :
    Tendsto (fun x : Box => ((2*prescribed k x.1:ℕ):ℝ)^2*(2*M.unitLoss i.val x) /
      M.excess (stamp x.1)) lateBoxes (𝓝 (28/3*(k:ℝ)^2*M.energyRate)) := by
  have t := ((prescribed_limit k).mul (M.unit_ratio i)).const_mul 2
  rw [show 2*(4*(k:ℝ)^2*(7/6*M.energyRate)) = 28/3*(k:ℝ)^2*M.energyRate by ring] at t
  refine Theory.Creutz.iterated (m:=latticeLimit) (f:=fun n x =>
    ((2*prescribed k n:ℕ):ℝ)^2*(2*M.unitLoss i.val (n,x))/M.excess (stamp n)) ?_ t
  filter_upwards with n
  have a := (((M.raw_limit i.property n 1).const_mul 2).const_mul
    (((2*prescribed k n:ℕ):ℝ)^2)).div_const (M.excess (stamp n))
  have e : ((2*prescribed k n:ℕ):ℝ)^2*(2*M.rawLoss i.val n 1)/M.excess (stamp n) =
      2*(((2*prescribed k n:ℕ):ℝ)^2/stamp n *
        (stamp n*M.rawLoss i.val n 1 / M.radialData.Y (stamp n))) := by
    rw [M.radial_excess (stamp_pos n)]
    have p := stamp_pos n
    have v := M.excess_pos p
    field_simp
  rw [e] at a
  exact a

end
end WilsonPublicCheck.MatchedModel

#print axioms WilsonPublicCheck.MatchedModel.prescribed_limit
#print axioms WilsonPublicCheck.MatchedModel.normalized_limit
