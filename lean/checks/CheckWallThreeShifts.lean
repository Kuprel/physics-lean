import checks.CheckSlabTripleScore
import checks.CheckWallGradientProfile

/-!
# What an odd detector implies at three separations

The two lengths are arbitrary integer functions of the physical
time. The half-period eventually contains every such construction
because the period limit precedes the late-time limit.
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

theorem length_room (j : ℕ → ℕ) : ∀ᶠ x in lateBoxes,
    j x.1 * (M.run.family.denominator x.2.2).val ≤
      half M.run.family x.2.2 (M.data.periods x.2.1) := by
  have h : Tendsto (fun v => (M.run.family.period (M.data.periods v)).val) atTop atTop :=
    M.run.family.periodStrict.tendsto_atTop.comp M.data.increasing.tendsto_atTop
  refine eventually_curry_iff.mpr (Eventually.of_forall fun n => eventually_curry_iff.mpr ?_)
  filter_upwards [h.eventually (eventually_ge_atTop (2*j n))] with v r
  filter_upwards with k
  dsimp only [half,PNat.mul_coe]
  rw [Nat.le_div_iff_mul_le (by decide : 0 < (2:ℕ)),mul_comm _ 2,← mul_assoc]
  exact Nat.mul_le_mul_right _ r

variable {D η r s : ℝ}

theorem triple_capture (L H : ℕ → ℕ)
    (wider : ∀ n w : ℕ, (2*(w:ℝ))^2 ≤ D*stamp n → w ≤ L n)
    (a : 0 < η) (c : η ≤ 1) (b : 0 ≤ r) :
    ∀ᶠ x in lateBoxes, M.captured i.property D (1-η^2) x →
      let m := M.gradientCurve i x
      let j := 2*L x.1
      let h := H x.1
      form r (m j) (m (j+h)) (m (j+(h+h))) ≤ 4*(r+1)^2*η := by
  have := M.run.family.probability
  have := M.run.family.invariantHaar
  have vis : ∀ᶠ x in lateBoxes, ∀ U V, EqOn U V
      (front _ (half M.run.family x.2.2 (M.data.periods x.2.1))) →
      M.singleInsertion x.2 x.1 U = M.singleInsertion x.2 x.1 V :=
    eventually_curry_iff.mpr (Eventually.of_forall M.single_visible)
  filter_upwards [M.length_room (fun n => 2*L n + H n),vis,M.unitLoss_pos i.property]
    with x room u z
  rintro ⟨w,p,q,y,t⟩
  have j := wider x.1 w q
  have v : M.unitLoss i.val x = M.losses i x 1 := by simp [unitLoss,losses]
  have r₀ := mul_pos (by norm_num : (0:ℝ)<2) z
  dsimp only [gradientCurve]
  rw [v,M.losses_eq] at t r₀ ⊢
  exact force_reading _ _ (Equiv.swap timeAxis i.val) y _ (M.unit_grid x.2 i.property)
    (even_period M.data.trajectory _ _) (fun _ _ g => u _ _ (g.mono subset_union_left))
    j (p.trans_le j) room a c b r₀ t

theorem wider_steps (d : 0 < D) (m : 0 < M.energyRate) (u : Real.sqrt (D*M.energyRate) ≤ s)
    (n w : ℕ) (b : (2*(w:ℝ))^2 ≤ D*stamp n) :
    w ≤ steps stamp M.energyRate s n := by
  rw [Real.sqrt_mul d.le] at u
  have g := Real.sqrt_le_sqrt b
  rw [Real.sqrt_sq (by positivity),Real.sqrt_mul d.le] at g
  have h := g.trans (mul_le_mul_of_nonneg_right ((le_div_iff₀ (Real.sqrt_pos.mpr m)).mpr u)
    (Real.sqrt_nonneg _))
  have f := h.trans (WallGradient.covers stamp M.energyRate s n)
  rw [walk,Nat.cast_mul,Nat.cast_ofNat] at f
  exact_mod_cast (le_of_mul_le_mul_left f (by norm_num : (0:ℝ) < 2))

end
end WilsonPublicCheck.MatchedModel

#print axioms WilsonPublicCheck.MatchedModel.length_room
#print axioms WilsonPublicCheck.MatchedModel.triple_capture
#print axioms WilsonPublicCheck.MatchedModel.wider_steps
