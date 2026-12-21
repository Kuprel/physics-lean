import CheckWidthRate
import math.WilsonDiffusion

/-!
# Spatial sign changes for the Wilson energy increment

At squared distance d times the time separation, the normalized
correlation tends to the same explicit profile on each spatial axis.
No limit is assumed to have a strictly positive exponential rate.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory Set Filter Topology Real
noncomputable section
open YangMills WilsonLaplace WilsonInvariant WilsonAxes WilsonInvariant.Data
open Wilson Wilson.ObservablePhases Reflected Reflected.EuclideanData

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {i : Axis} {s : ℕ → ℝ} {d : ℝ}

theorem covariant_density : Quartic.Covariant timeAxis M.data.density := by
  intro x p
  exact ⟨M.data.responses x,fun R => M.data.responses_turn p R timeAxis timeAxis timeAxis timeAxis⟩

def offAxis (i : Axis) (n : ℕ) (r : ℝ) :=
  WilsonLaplace.increment timeAxis M.data.density (Quartic.point timeAxis i (stamp n) r)

theorem spatialLoss_eq (a : i ∈ side timeAxis) (n : ℕ) (r : ℝ) :
    M.spatialLoss n r = 6*(M.level n - M.offAxis i n r) := by
  have e := Quartic.transverse_eq M.data.density_balance M.data.density_positive
    M.data.density_anti M.density_limit (fun _ p => M.density_above p)
    M.covariant_density a (stamp_pos n) r
  rw [← M.level_eq n]
  exact e

theorem offAxis_along (a : i ∈ side timeAxis) {N : ℕ → ℕ}
    (k : Tendsto N atTop atTop) (h : Tendsto (fun n => s n ^ 2 / stamp (N n)) atTop (𝓝 d)) :
    Tendsto (fun n => M.offAxis i (N n) (s n) / M.level (N n)) atTop
      (𝓝 (shape (M.energyRate*d))) := by
  rcases M.energyRate_nonneg.eq_or_lt with e|e
  · have z := M.coefficient_limit.comp k
    rw [← e,mul_zero] at z
    have u := (h.mul z).div_const 6
    rw [mul_zero,zero_div] at u
    have f : Tendsto (fun n => 1 - M.offAxis i (N n) (s n) / M.level (N n))
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u ?_ ?_
      · filter_upwards with n
        have p : 0 ≤ M.spatialLoss (N n) (s n) :=
          Finset.sum_nonneg fun j b =>
            (increment_pos M.data.density_positive).loss_nonneg b (stamp_pos (N n)) _
        rw [M.spatialLoss_eq a] at p
        exact sub_nonneg.mpr ((div_le_one (M.level_pos (N n))).mpr (by linarith only [p]))
      filter_upwards with n
      have v := M.loss_le_coefficient (N n) (abs_nonneg (s n))
      rw [M.spatialLoss_eq a,sq_abs,offAxis,
        Quartic.increment_same M.covariant_density a a (sq_abs _) (stamp_pos (N n))] at v
      have p := stamp_pos (N n)
      have q := M.level_pos (N n)
      simp only [Function.comp_apply]
      unfold offAxis
      field_simp
      linarith only [v]
    have v := f.const_sub 1
    rw [← e,show shape (0*d) = 1 by norm_num [shape]]
    simpa only [sub_sub_cancel,sub_zero] using! v
  · have y := Quartic.increment_limit M.data.density_balance M.data.density_positive
      M.data.density_anti M.density_limit (fun _ p => M.density_above p)
      M.covariant_density (stamp_limit.comp k) h a e
    apply y.congr
    intro n
    rw [← M.level_eq (N n)]
    rfl

theorem offAxis_limit (a : i ∈ side timeAxis)
    (h : Tendsto (fun n => s n ^ 2 / stamp n) atTop (𝓝 d)) :
    Tendsto (fun n => M.offAxis i n (s n) / M.level n) atTop
      (𝓝 (shape (M.energyRate*d))) :=
  M.offAxis_along a tendsto_id h

def spatialRatio (i : Axis) (s : ℕ → ℝ) (x : ℕ × ℕ × ℕ) :=
  M.lateral x.2 x.1 i (s x.1) / M.signal x

theorem spatialRatio_limit (a : i ∈ side timeAxis)
    (h : Tendsto (fun n => s n ^ 2 / stamp n) atTop (𝓝 d)) :
    Tendsto (M.spatialRatio i s) lateBoxes (𝓝 (shape (M.energyRate*d))) := by
  have k (n : ℕ) :
      Tendsto (fun b => M.spatialRatio i s (n,b)) latticeLimit
        (𝓝 (M.offAxis i n (s n) / M.level n)) := by
    have m : Tendsto (fun b => M.lateral b n i (s n)) latticeLimit
        (𝓝 (M.offAxis i n (s n))) := by
      simp only [lateral,dif_pos a]
      exact M.response_limit n _
    exact m.div (M.reading_limit n) (M.level_pos n).ne'
  have j := M.offAxis_limit a h
  apply tendsto_order.mpr
  constructor
  · intro y v
    apply eventually_curry_iff.mpr
    filter_upwards [j.eventually (lt_mem_nhds v)] with n p
    exact (k n).eventually (lt_mem_nhds p)
  intro y v
  apply eventually_curry_iff.mpr
  filter_upwards [j.eventually (gt_mem_nhds v)] with n p
  exact (k n).eventually (gt_mem_nhds p)

def lowerRoot := 5 - sqrt 10
def upperRoot := 5 + sqrt 10

theorem root_pos : 0 < lowerRoot := by
  unfold lowerRoot
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10)]

theorem root_lt : lowerRoot < upperRoot := by
  unfold lowerRoot upperRoot
  linarith [Real.sqrt_pos.mpr (show (0:ℝ) < 10 by norm_num)]

theorem shape_sign (z : ℝ) : shape z ≤ 0 ↔ lowerRoot ≤ z ∧ z ≤ upperRoot := by
  have v (a b : ℝ) (p : 0 < b) : a*b ≤ 0 ↔ a ≤ 0 := by
    simpa only [zero_mul] using (show a*b ≤ 0*b ↔ a ≤ 0 from mul_le_mul_iff_of_pos_right p)
  rw [shape,v _ _ (exp_pos _)]
  have k := Real.sq_sqrt (show (0:ℝ) ≤ 10 by norm_num)
  unfold lowerRoot upperRoot
  constructor
  · intro h
    constructor <;> by_contra! e <;> nlinarith only [h,k,Real.sqrt_nonneg 10,e]
  rintro ⟨a,b⟩
  nlinarith only [k,mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

theorem shape_negative {z : ℝ} (a : lowerRoot < z) (b : z < upperRoot) : shape z < 0 := by
  rw [shape]
  apply mul_neg_of_neg_of_pos _ (exp_pos _)
  unfold lowerRoot at a
  unfold upperRoot at b
  nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 10 by norm_num),
    mul_pos (sub_pos.mpr a) (sub_pos.mpr b)]

/-- Eventual negativity is forced strictly between the two roots. -/
theorem negative_between (a : i ∈ side timeAxis)
    (h : Tendsto (fun n => s n ^ 2 / stamp n) atTop (𝓝 d))
    (b : lowerRoot < M.energyRate*d) (c : M.energyRate*d < upperRoot) :
    ∀ᶠ x in lateBoxes, M.lateral x.2 x.1 i (s x.1) < 0 := by
  filter_upwards [M.signal_pos,(M.spatialRatio_limit a h).eventually
    (gt_mem_nhds (shape_negative b c))] with x p v
  exact neg_of_div_neg_left v p.le

/-- At either endpoint cofinal nonpositivity gives the weak inequalities.
No margin relative to the axial reading is required. -/
theorem rate_of_sign (a : i ∈ side timeAxis)
    (h : Tendsto (fun n => s n ^ 2 / stamp n) atTop (𝓝 d))
    (b : ∃ᶠ x in lateBoxes, M.lateral x.2 x.1 i (s x.1) ≤ 0) :
    lowerRoot ≤ M.energyRate*d ∧ M.energyRate*d ≤ upperRoot := by
  apply (shape_sign _).mp
  apply le_of_tendsto_of_tendsto_of_frequently (M.spatialRatio_limit a h) tendsto_const_nhds
  exact (b.and_eventually M.signal_pos).mono fun _ v =>
    div_nonpos_of_nonpos_of_nonneg v.1 v.2.le

def scaledDistance (d : ℝ) (n : ℕ) := sqrt (d*stamp n)

theorem scaledDistance_limit (p : 0 ≤ d) :
    Tendsto (fun n => scaledDistance d n ^ 2 / stamp n) atTop (𝓝 d) := by
  apply tendsto_const_nhds.congr
  intro n
  rw [scaledDistance,Real.sq_sqrt (mul_nonneg p (stamp_pos n).le),
    mul_div_cancel_right₀ _ (stamp_pos n).ne']

theorem sign_iff (a : i ∈ side timeAxis) :
    0 < M.energyRate ↔ ∃ d : ℝ, 0 < d ∧
      ∃ᶠ x in lateBoxes, M.lateral x.2 x.1 i (scaledDistance d x.1) ≤ 0 := by
  constructor
  · intro p
    have v : 0 < (5:ℝ)/M.energyRate := by positivity
    have e : M.energyRate*(5/M.energyRate) = 5 := mul_div_cancel₀ _ p.ne'
    have f : 0 < sqrt 10 := by positivity
    refine ⟨_,v,Eventually.frequently ?_⟩
    exact (M.negative_between a (scaledDistance_limit v.le)
      (by rw [e,lowerRoot]; linarith) (by rw [e,upperRoot]; linarith)).mono fun _ w => w.le
  rintro ⟨d,p,h⟩
  exact pos_of_mul_pos_left (root_pos.trans_le
    (M.rate_of_sign a (scaledDistance_limit p.le) h).1) p.le

theorem gap_of_sign (a : i ∈ side timeAxis)
    (h : Tendsto (fun n => s n ^ 2 / stamp n) atTop (𝓝 d)) (p : 0 < d)
    (b : ∃ᶠ x in lateBoxes, M.lateral x.2 x.1 i (s x.1) ≤ 0) :
    let Δ := lowerRoot/d/8000000
    0 < Δ ∧ Disjoint M.spectrum (Ioo 0 Δ) := by
  have q := div_pos root_pos p
  have e := (div_le_iff₀ p).mpr (M.rate_of_sign a h b).1
  exact ⟨div_pos q (by norm_num),M.data.energy_gap q ((M.fast_iff q).mpr e)⟩

end MatchedModel

/-- A sign test requiring a single displaced reading per box. -/
theorem matched_of_spatial_sign
    (h : ∀ G, ∃ M : MatchedModel G, ∃ i ∈ side timeAxis, ∃ d : ℝ, 0 < d ∧
      ∃ᶠ x in MatchedModel.lateBoxes,
        M.lateral x.2 x.1 i (MatchedModel.scaledDistance d x.1) ≤ 0) :
    MatchedGap := by
  apply matched_gap_iff.mpr
  intro G
  obtain ⟨M,i,a,w⟩ := h G
  have p := (M.sign_iff a).mpr w
  exact ⟨M,_,by positivity,M.gap_of_energyRate p⟩

end
end WilsonPublicCheck

#print axioms Theory.WilsonLaplace.Quartic.expansion
#print axioms Theory.WilsonLaplace.Quartic.profile_eq
#print axioms Theory.WilsonLaplace.Quartic.increment_limit
#print axioms WilsonPublicCheck.MatchedModel.spatialRatio_limit
#print axioms WilsonPublicCheck.MatchedModel.negative_between
#print axioms WilsonPublicCheck.MatchedModel.rate_of_sign
#print axioms WilsonPublicCheck.MatchedModel.sign_iff
#print axioms WilsonPublicCheck.MatchedModel.gap_of_sign
#print axioms WilsonPublicCheck.matched_of_spatial_sign
