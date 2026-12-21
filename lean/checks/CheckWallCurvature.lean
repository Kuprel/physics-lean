import checks.CheckWallScaleTest
import checks.CheckWallGradientProfile

/-!
# A uniform bending allowance

One large integer suffices for both estimates needed to pass
from adjacent detectors to three ordinary readings. It depends
only on the model, the width multiplier, and the fraction.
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

theorem wide_budget (k : ℕ) (e : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ᶠ x in lateBoxes,
      256*(2*M.unitLoss i.val x) ≤ (N:ℝ)^2*(ε*(2*M.unitLoss i.val x)) ∧
      16*((2*prescribed k x.1:ℕ):ℝ)^2*(2*M.unitBend i.val x) ≤
        (N:ℝ)^2*(ε*(2*M.unitLoss i.val x)) := by
  let B := 27/5*M.energyRate + 1
  let A := max 256 (1024*(k:ℝ)^2*B)
  have ap : 0 < A := lt_of_lt_of_le (by norm_num : (0:ℝ) < 256) (le_max_left _ _)
  obtain ⟨N,n⟩ := exists_nat_gt (Real.sqrt (A/ε))
  have p := (Real.sqrt_nonneg _).trans_lt n
  have c : A ≤ (N:ℝ)^2*ε := by
    rw [← div_le_iff₀ e]
    exact (Real.sqrt_le_iff.mp n.le).2
  refine ⟨N,by exact_mod_cast p,?_⟩
  have b := (M.three_limit i.property).eventually
    (gt_mem_nhds (show 27/5*M.energyRate < B by unfold B; linarith))
  filter_upwards [M.unitLoss_pos i.property,M.bend_positive i.property,b] with x v u y
  have w : ((2*prescribed k x.1:ℕ):ℝ)^2 ≤ 64*(k:ℝ)^2*stamp x.1 := by
    push_cast
    exact (prescribed_budget k x.1).1
  have z : stamp x.1*M.unitBend i.val x ≤ B*M.unitLoss i.val x := (div_le_iff₀ v).mp y.le
  constructor
  · have r := (show 256 ≤ A from le_max_left _ _).trans c
    linarith only [mul_le_mul_of_nonneg_right r v.le]
  have r := (show 1024*(k:ℝ)^2*B ≤ A from le_max_right _ _).trans c
  linarith only [mul_le_mul_of_nonneg_right r v.le,mul_le_mul_of_nonneg_right w u.le,
    mul_le_mul_of_nonneg_left z (sq_nonneg (k:ℝ))]

theorem gradient_units (x : Box) :
    let C := M.run.family
    let P := rp C.haar (C.beta x.2.2 (M.data.periods x.2.1))
      (l := C.period (M.data.periods x.2.1)*C.denominator x.2.2)
    let z := M.gridStep x.2 i.property 1
    let F := gradient (M.singleInsertion x.2 x.1) z
    P F F = 2*M.unitLoss i.val x ∧
      P (gradient F z) (gradient F z) = 2*M.unitBend i.val x := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  have r : M.unitLoss i.val x = M.losses i x 1 := by simp [unitLoss,losses]
  have s : M.unitBend i.val x = 4*M.losses i x 1 - M.losses i x 2 := by
    rw [unitBend,r]; simp [losses]
  dsimp only
  rw [s,r,M.losses_eq]
  exact ⟨read_size _ _ _ _,read_bend _ _ _ _⟩

end
end WilsonPublicCheck.MatchedModel

#print axioms WilsonPublicCheck.MatchedModel.wide_budget
#print axioms WilsonPublicCheck.MatchedModel.gradient_units
