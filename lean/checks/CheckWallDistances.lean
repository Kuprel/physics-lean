import checks.CheckWallFrontier
import math.WallDistance

/-!
# A controlled spatial shift in the ordered Wilson limits

The shift can depend on the physical time only. The bounds on the
endpoint difference and on one step hold simultaneously after taking
the cutoff, period and time limits in the registered order.
-/
namespace WilsonPublicCheck.MatchedModel
noncomputable section
set_option autoImplicit false
open Theory UnsolvedTargets.Infrared MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror WallResponse
open Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace Spatial
open SideMirror WilsonInvariant WilsonInvariant.Data
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable
attribute [local instance] Mirror.periodic_prob

variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {i : Axis} {ε : ℝ}

def travel (ε : ℝ) (n : ℕ) := WallDistance.length M.radialData ε (stamp n)

theorem q_strict {t : ℝ} (p : 0 < t) : 0 < M.radialData.radialQ t :=
  div_pos (M.radialData.x_positive M.second_strict M.bendRate_anti p) p

theorem travel_pos (e : 0 < ε) (n : ℕ) : 0 < M.travel ε n :=
  WallDistance.positive M.radialData (stamp_pos n) e (M.q_strict (stamp_pos n))

theorem travel_bound (e : 0 < ε) (n : ℕ) :
    (M.travel ε n:ℝ) ≤ (Real.sqrt (16/(3*ε))+1)*stamp n := by
  have h := M.plateau_limit.sub_const M.plateau
  rw [sub_self] at h
  exact WallDistance.linear M.radialData
    (h.congr' ((eventually_gt_atTop 0).mono fun _ u => (M.radial_excess u).symm))
    (show 1 ≤ stamp n by unfold stamp; linarith) e

theorem travel_root (e : 0 < ε) (p : 0 < M.energyRate) (n : ℕ) :
    (M.travel ε n:ℝ) ≤ (Real.sqrt (32/(ε*M.energyRate))+1)*Real.sqrt (stamp n) :=
  WallDistance.diffusive M.radialData p (show 1 ≤ stamp n by unfold stamp; linarith) e

theorem travel_requires_rate {K : ℝ} (e : 0 < ε)
    (b : ∃ᶠ n in atTop, (M.travel ε n:ℝ)^2 ≤ K*stamp n) :
    32 ≤ K*ε*M.energyRate := by
  apply WallDistance.necessary M.radialData e (fun _ t => M.q_strict t)
  intro h
  exact b (stamp_limit.eventually h)

theorem endpoint_small (a : i ∈ side timeAxis) (e : 0 < ε) :
    ∀ᶠ x in lateBoxes, 16*M.rawReading x.2 x.1 i (M.travel ε x.1) <
      (M.travel ε x.1:ℝ)^2 * (ε*M.unitLoss i x) := by
  have g := M.radialData.scaled_side_limit M.second_strict M.bendRate_anti
    (fun _ p => M.bendRate_lower p) M.energyRate_nonneg stamp_limit M.bendRate_limit
    (S:=fun _ => 1) (Eventually.of_forall fun _ => zero_lt_one)
    (tendsto_const_nhds.div_atTop stamp_limit)
  apply eventually_curry_iff.mpr
  filter_upwards [g.eventually (lt_mem_nhds (by norm_num : (1:ℝ) < 7/6))] with n j
  have x := M.q_strict (stamp_pos n)
  rw [scaledSide,one_pow,one_mul,lt_div_iff₀ x,one_mul] at j
  have k : 16*M.rawLoss i n (M.travel ε n) <
      (M.travel ε n:ℝ)^2 * (ε*M.rawLoss i n 1) := by
    rw [M.raw_radial a,M.raw_radial a]
    exact WallDistance.short_sum M.radialData (stamp_pos n) e x j.le
  exact ((M.raw_limit a n (M.travel ε n)).const_mul 16).eventually_lt
    (((M.raw_limit a n 1).const_mul ε).const_mul ((M.travel ε n:ℝ)^2)) k

theorem one_step_small (a : i ∈ side timeAxis) (e : 0 < ε) :
    ∀ᶠ x in lateBoxes, 16*M.unitBend i x < ε*M.unitLoss i x := by
  have t : Tendsto (fun x : Box => stamp x.1) lateBoxes atTop := by
    refine tendsto_atTop.2 fun c => eventually_curry_iff.mpr ?_
    filter_upwards [stamp_limit.eventually (eventually_ge_atTop c)] with n h
    exact Eventually.of_forall fun _ => h
  have v := ((M.three_limit a).const_mul 16).div_atTop t
  filter_upwards [v.eventually (gt_mem_nhds e),M.unitLoss_pos a] with x j k
  have p := stamp_pos x.1
  field_simp at j
  linarith only [j]

theorem grid_formula (b : ℕ × ℕ) (a : i ∈ side timeAxis) (k : ℕ) (j : Axis) :
    (M.gridStep b a k).val j = if j = i then
      (((M.run.family.denominator b.2).val:ℤ) * k : ℤ) else 0 := by
  let C := M.run.family
  have v : symmetric C b.2 ((k:ℝ) • axis i) j =
      if j = i then ((C.denominator b.2).val:ℤ) * k else 0 := by
    by_cases h : j = i
    · subst j
      simp [symmetric,axis,not_lt_of_ge (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
      exact_mod_cast round_intCast (α:=ℝ) (((C.denominator b.2).val:ℤ) * k)
    simp [symmetric,axis,h]
  change (symmetric C b.2 ((k:ℝ) • axis i) j :
    ZMod (C.period (M.data.periods b.1) * C.denominator b.2).val) = _
  rw [v]

theorem grid_copies (b : ℕ × ℕ) (a : i ∈ side timeAxis)
    (f : C(Configuration G.val (M.run.family.period (M.data.periods b.1) *
      M.run.family.denominator b.2),ℂ)) (k : ℕ) :
    copiesAt (M.gridStep b a 1) f k = moved f (M.gridStep b a k) := by
  induction k with
  | zero =>
    have eq : (M.gridStep b a 0).val = 0 := by
      funext j
      simp [M.grid_formula b a]
      exact Int.cast_zero
    change f = f.comp (shifted _ _)
    rw [eq]
    apply ContinuousMap.ext
    intro U
    change f U = f (fun j => U (j.1+0,j.2))
    simp
  | succ k ih =>
    have eq : (M.gridStep b a k).val + (M.gridStep b a 1).val =
        (M.gridStep b a (k+1)).val := by
      funext j
      simp only [Pi.add_apply,M.grid_formula]
      rw [← Int.cast_add]
      congr 1
      split
      · push_cast
        ring
      exact add_zero _
    rw [copiesAt,ih]
    apply ContinuousMap.ext
    intro U
    apply congrArg f
    funext j
    change U (j.1+(M.gridStep b a k).val+(M.gridStep b a 1).val,j.2) =
      U (j.1+(M.gridStep b a (k+1)).val,j.2)
    rw [add_assoc,eq]

theorem travel_room (D ε : ℝ) : ∀ᶠ x in lateBoxes, ∀ w : ℕ, (2*(w:ℝ))^2 ≤ D*stamp x.1 →
    2*((w+M.travel ε x.1)*(M.run.family.denominator x.2.2).val) <
    (M.run.family.period (M.data.periods x.2.1) * M.run.family.denominator x.2.2).val := by
  apply eventually_curry_iff.mpr
  filter_upwards with n
  obtain ⟨k,e⟩ := exists_nat_gt (D*stamp n)
  have h : Tendsto (fun j => (M.run.family.period (M.data.periods j)).val) atTop atTop :=
    M.run.family.periodStrict.tendsto_atTop.comp M.data.increasing.tendsto_atTop
  apply eventually_curry_iff.mpr
  filter_upwards [h.eventually (eventually_gt_atTop (2*(k+M.travel ε n)))] with j r
  filter_upwards with l
  intro w b
  have a : (w:ℝ) ≤ (w:ℝ)^2 := by exact_mod_cast (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) w)
  have q : w ≤ k := by
    exact_mod_cast (show (w:ℝ) ≤ k by nlinarith only [a,b,e,sq_nonneg (w:ℝ)])
  dsimp only [PNat.mul_coe]
  rw [← Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right q _)) r) (M.run.family.denominator l).property

end
end WilsonPublicCheck.MatchedModel

#print axioms WilsonPublicCheck.MatchedModel.travel
#print axioms WilsonPublicCheck.MatchedModel.q_strict
#print axioms WilsonPublicCheck.MatchedModel.travel_pos
#print axioms WilsonPublicCheck.MatchedModel.travel_bound
#print axioms WilsonPublicCheck.MatchedModel.travel_root
#print axioms WilsonPublicCheck.MatchedModel.travel_requires_rate
#print axioms WilsonPublicCheck.MatchedModel.endpoint_small
#print axioms WilsonPublicCheck.MatchedModel.one_step_small
#print axioms WilsonPublicCheck.MatchedModel.grid_formula
#print axioms WilsonPublicCheck.MatchedModel.grid_copies
#print axioms WilsonPublicCheck.MatchedModel.travel_room
