import CheckSpatial
import math.WilsonWidth

/-!
# Testing the spatial width of the energy increment

The comparison is uniform in the displacement. The time distances
are the same ones used for the finite Wilson wall measurements.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

open WilsonLaplace WilsonInvariant Real
open WilsonHankel WilsonTime Wilson Wilson.ObservablePhases
open Reflected Reflected.EuclideanData
open scoped Classical
namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {r s α : ℝ}

def level (n : ℕ) : ℝ := secondDiff M.samplesAt (2*n)

def stamp (n : ℕ) := 2 + 2*(n:ℝ)

theorem stamp_pos (n : ℕ) : 0 < stamp n := by unfold stamp; positivity

theorem stamp_next (n : ℕ) : stamp (n+1) = stamp n + 2 := by
  simp only [stamp,Nat.cast_succ]
  ring

theorem stamp_limit : Tendsto stamp atTop atTop :=
  tendsto_atTop_add_const_left _ _
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2))

theorem level_pos (n : ℕ) : 0 < M.level n := M.second_pos _

theorem level_eq (n : ℕ) : WilsonInvariant.change M.radialData.Y (stamp n) = M.level n := by
  have p := stamp_pos n
  rw [WilsonInvariant.change,M.radial_excess p,M.radial_excess (show 0 < stamp n+1 by positivity),
    M.radial_excess (show 0 < stamp n+2 by positivity)]
  simp only [level,secondDiff,samplesAt,stamp,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
    Nat.cast_mul,← add_assoc]

theorem neighbor_lt (n : ℕ) :
    M.level (n+1) < exp (-2*M.energyRate)*M.level n := by
  have a := M.samples_hankel.strict M.samples_limit (exp_pos _) (M.samples_contract le_rfl)
  unfold level
  rw [show -2*M.energyRate = -M.energyRate + -M.energyRate by ring,exp_add,Nat.mul_succ]
  linarith only [a (2*n+1),mul_lt_mul_of_pos_left (a (2*n)) (exp_pos (-M.energyRate))]

theorem neighbor_limit :
    Tendsto (fun n => M.level (n+1) / M.level n) atTop (𝓝 (exp (-2*M.energyRate))) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    have c : Continuous (fun y : ℝ => exp (-2*y)) := by fun_prop
    have u : ∀ᶠ y in 𝓝[>] M.energyRate, M.energyRate < y := self_mem_nhdsWithin
    obtain ⟨y,a,b⟩ := (u.and (c.continuousWithinAt.eventually (lt_mem_nhds hx))).exists
    obtain ⟨k,e⟩ := M.late_net_loss a
    filter_upwards [eventually_ge_atTop k] with n d
    apply b.trans_le
    rw [le_div_iff₀ (M.level_pos n)]
    apply le_of_tendsto_of_tendsto ((M.reading_limit n).const_mul _) (M.reading_limit _)
    filter_upwards [e,M.room_limit.eventually (eventually_ge_atTop (n+1))] with j r t
    linarith only [r _ d t,M.loss_balance j n]
  intro x hx
  exact Eventually.of_forall fun n =>
    ((div_lt_iff₀ (M.level_pos n)).mpr (M.neighbor_lt n)).trans hx

def spatialLoss (n : ℕ) (s : ℝ) :=
  transverse timeAxis (increment timeAxis M.data.density) (stamp n) s

theorem spatial_bounds (n : ℕ) (q : 0 ≤ s) :
    let d := s^2 / stamp (n+1)
    0 ≤ M.spatialLoss (n+1) s ∧
    M.spatialLoss (n+1) s ≤ d * (7*(M.level n - M.level (n+1)) +
      16/(stamp (n+1)+1)*M.level (n+1)) ∧
    d * (7/2*(M.level (n+1)-M.level (n+2))) - 12*d^2*M.level n ≤ M.spatialLoss (n+1) s := by
  have p : 2 < stamp (n+1) := by rw [stamp_next]; linarith [stamp_pos n]
  have e := width_bounds M.data.density_balance M.data.density_positive M.data.density_anti
    M.density_limit (fun _ t => M.density_above t) p q
  change let R := WilsonInvariant.change M.radialData.Y
         let d := s^2/stamp (n+1)
         let U := M.spatialLoss (n+1) s
         0 ≤ U ∧ U ≤ d * (7*(R (stamp (n+1)-2)-R (stamp (n+1))) +
           16/(stamp (n+1)+1) * R (stamp (n+1))) ∧
           d*(7/2*(R (stamp (n+1))-R (stamp (n+1)+2))) - 12*d^2*R (stamp (n+1)-2) ≤ U at e
  simpa only [show stamp (n+1)-2 = stamp n by rw [stamp_next,add_sub_cancel_right],
    ← stamp_next (n+1),M.level_eq] using! e

def upperWidth (n : ℕ) :=
  7 * (M.level n / M.level (n+1) - 1) + 16/(stamp (n+1)+1)

theorem upper_width_limit :
    Tendsto M.upperWidth atTop (𝓝 (7 * (exp (2*M.energyRate)-1))) := by
  have e : Tendsto (fun n => M.level n / M.level (n+1)) atTop (𝓝 (exp (2*M.energyRate))) := by
    simpa only [inv_div,← exp_neg,neg_mul,neg_neg] using
      M.neighbor_limit.inv₀ (exp_pos _).ne'
  have u : Tendsto (fun n => stamp (n+1)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (stamp_limit.comp (tendsto_add_atTop_nat 1))
  simpa only [add_zero] using! (((e.sub_const 1).const_mul 7).add
    ((tendsto_const_nhds (x:=16)).div_atTop u))

theorem spatial_upper (n : ℕ) (q : 0 ≤ s) :
    M.spatialLoss (n+1) s ≤ s^2 / stamp (n+1) * M.upperWidth n * M.level (n+1) := by
  apply (M.spatial_bounds n q).2.1.trans
  have e := M.level_pos (n+1)
  rw [mul_assoc]
  apply le_of_eq
  congr 1
  unfold upperWidth
  field_simp

/-- With no gap, the whole spatial profile flattens on every
fixed multiple of the square-root scale. -/
theorem flat_width (e : M.energyRate = 0) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 0 ≤ s →
      M.spatialLoss n s ≤ s^2/stamp n * ε * M.level n := by
  have t := M.upper_width_limit
  rw [e,mul_zero,exp_zero,sub_self,mul_zero] at t
  obtain ⟨k,z⟩ := eventually_atTop.mp (t.eventually (gt_mem_nhds p))
  filter_upwards [eventually_ge_atTop (k+1)] with n b
  obtain _|n := n
  · omega
  intro s q
  exact (M.spatial_upper n q).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (z n (by omega)).le (div_nonneg (sq_nonneg _) (stamp_pos _).le))
    (M.level_pos _).le)

theorem positive_width (e : 0 < M.energyRate) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 0 ≤ s → s^2/stamp n ≤ d →
      s^2/stamp n * c * M.level n ≤ M.spatialLoss n s := by
  let ρ := exp (-2*M.energyRate)
  have a : 0 < ρ := exp_pos _
  have b : ρ < 1 := exp_lt_one_iff.mpr (by linarith)
  let c := 1-ρ
  have v : 0 < c := sub_pos.mpr b
  refine ⟨c,c*ρ/24,v,by positivity,?_⟩
  obtain ⟨k,z⟩ := eventually_atTop.mp
    (M.neighbor_limit.eventually (lt_mem_nhds (half_lt_self a)))
  filter_upwards [eventually_ge_atTop (k+1)] with n l
  obtain _|n := n
  · omega
  intro s q j
  let d := s^2/stamp (n+1)
  have r : 0 ≤ d := div_nonneg (sq_nonneg _) (stamp_pos _).le
  have y := (lt_div_iff₀ (M.level_pos n)).mp (z n (by omega))
  have w : 12*d*M.level n ≤ c*M.level (n+1) := by
    have u := mul_le_mul_of_nonneg_right (show d ≤ c*ρ/24 from j) (M.level_pos n).le
    linarith only [u,mul_le_mul_of_nonneg_left y.le v.le]
  have g : c * M.level (n+1) ≤ M.level (n+1) - M.level (n+2) := by
    unfold c ρ
    linarith only [M.neighbor_lt (n+1)]
  apply le_trans _ (M.spatial_bounds n q).2.2
  change d*c*M.level (n+1) ≤ d*(7/2*(M.level (n+1)-M.level (n+2))) - 12*d^2*M.level n
  linarith only [mul_le_mul_of_nonneg_left g r,mul_le_mul_of_nonneg_left w r,
    mul_nonneg r (mul_nonneg v.le (M.level_pos (n+1)).le)]

theorem width_iff :
    0 < M.energyRate ↔ ∃ c : ℝ, 0 < c ∧
      ∃ᶠ n : ℕ in atTop, c * M.level n ≤ stamp n * M.spatialLoss n 1 := by
  constructor
  · intro p
    obtain ⟨c,d,e,r,h⟩ := M.positive_width p
    refine ⟨c,e,Eventually.frequently ?_⟩
    have z := (tendsto_const_nhds (x:=(1:ℝ)^2)).div_atTop stamp_limit
    filter_upwards [h,z.eventually (gt_mem_nhds r)] with n f u
    have j := f 1 zero_le_one u.le
    have a := stamp_pos n
    field_simp at j
    linarith only [j]
  rintro ⟨c,u,z⟩
  by_contra! k
  obtain ⟨n,a,b⟩ := (z.and_eventually (M.flat_width (le_antisymm k M.energyRate_nonneg)
    (half_pos u))).exists
  have h := b 1 zero_le_one
  have v := stamp_pos n
  field_simp at h
  linarith only [a,h,mul_pos u (M.level_pos n)]

theorem square_root_iff :
    0 < M.energyRate ↔ ∃ d c : ℝ, 0 < d ∧ 0 < c ∧
      ∃ᶠ n : ℕ in atTop, c * M.level n ≤ M.spatialLoss n (√(d * stamp n)) := by
  constructor
  · intro p
    obtain ⟨c,d,e,r,h⟩ := M.positive_width p
    refine ⟨d,d*c,r,mul_pos r e,Eventually.frequently ?_⟩
    filter_upwards [h] with n a
    have u := stamp_pos n
    have z : (√(d * stamp n))^2 / stamp n = d := by
      rw [sq_sqrt (by positivity),mul_div_cancel_right₀ _ u.ne']
    simpa only [z] using a _ (sqrt_nonneg _) z.le
  rintro ⟨d,c,p,q,b⟩
  by_contra! k
  have j : 0 < c/(2*d) := by positivity
  obtain ⟨n,e,f⟩ := (b.and_eventually (M.flat_width (le_antisymm k M.energyRate_nonneg) j)).exists
  have u := stamp_pos n
  have z := e.trans (f _ (sqrt_nonneg _))
  rw [sq_sqrt (by positivity),mul_div_cancel_right₀ _ u.ne',
    show d * (c/(2*d)) = c/2 by field_simp] at z
  exact (mul_lt_mul_of_pos_right (half_lt_self q) (M.level_pos _)).not_ge z

theorem wide_of_no_gap (a : ¬∃ Δ : ℝ, 0 < Δ ∧ Disjoint M.spectrum (Ioo 0 Δ))
    {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 0 ≤ s →
      M.spatialLoss n s ≤ s^2/stamp n * ε * M.level n :=
  M.flat_width (M.slow_iff.mp (M.slow_of_no_gap a)) p

end MatchedModel

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.neighbor_limit
#print axioms WilsonPublicCheck.MatchedModel.spatial_bounds
#print axioms WilsonPublicCheck.MatchedModel.width_iff
#print axioms WilsonPublicCheck.MatchedModel.square_root_iff
#print axioms WilsonPublicCheck.MatchedModel.wide_of_no_gap
