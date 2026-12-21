import CheckBendRate

/-!
# A negative reading relative to the same-time Wilson signal

At arbitrarily late separations the negative reading has a uniform
fraction of the original reflected square. This gives a one-sided
tail test. Only the negative part outside the square-root ball, up to
the last time in the triple, needs to be controlled.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory Set Filter Topology Real
noncomputable section
open YangMills WilsonLaplace WilsonInvariant WilsonAxes WilsonInvariant.Data
open Reflected

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {n : ℕ} {s D : ℝ} {i : Axis}

theorem margin_constant : (1:ℝ)/15000 < exp (-6)/35 := by
  have k : exp 1 < 273/100 := by linarith only [exp_one_lt_d9]
  have b := pow_lt_pow_left₀ k (exp_pos _).le (by decide : (6:ℕ) ≠ 0)
  rw [← exp_nat_mul] at b
  norm_num at b
  rw [exp_neg,← one_div]
  field_simp
  linarith only [b]

theorem scaled_lower (a : i ∈ side timeAxis) (p : 0 < s) (e : M.offAxis i n s < 0) :
    3/5 < s^2/stamp n * M.bendRate (stamp n) := by
  have u := stamp_pos n
  have v := M.level_pos n
  have l := M.loss_le_coefficient n p.le
  rw [M.spatialLoss_eq a] at l
  have k : 6*stamp n < M.widthCoefficient n * s^2 := by
    apply lt_of_mul_lt_mul_right _ v.le
    linarith only [l,mul_neg_of_pos_of_neg u e]
  have d : 16/(stamp n+1) ≤ 3*M.bendRate (stamp n) := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [M.bendRate_floor u,M.bendRate_pos u]
  have b : M.widthCoefficient n ≤ 10*M.bendRate (stamp n) := by
    linarith only [(M.coefficient_bounds n).2,(M.slope_bracket n).2,d]
  rw [div_mul_eq_mul_div,lt_div_iff₀ u]
  linarith only [k,mul_le_mul_of_nonneg_right b (sq_nonneg s)]

theorem strong_at (a : i ∈ side timeAxis) (q : 100 ≤ stamp n)
    (h : M.radialData.StableTime (stamp n)) :
    ∃ s ∈ Ioo 0 (stamp n+2),
      s^2/stamp n * M.bendRate (stamp n) ∈ Ioo (3/5:ℝ) 12 ∧
      M.offAxis i n s < -(M.level n / 15000) := by
  have p := stamp_pos n
  have d := M.level_pos n
  obtain ⟨b,u,j,_⟩ := M.radialData.search_bounds M.second_strict p
  have k := M.radialData.stable_core M.second_strict M.bendRate_anti q h
  rw [M.level_eq] at k
  obtain ⟨s,r,y⟩ := M.offAxis_from_bend (n:=n) (K:=M.level n / 15000) a b
    (by linarith only [k,mul_lt_mul_of_pos_right margin_constant d])
  refine ⟨s,⟨r.1,r.2.trans_le u⟩,⟨M.scaled_lower a r.1
    (y.trans (neg_neg_of_pos (by positivity))),?_⟩,y⟩
  rw [div_mul_eq_mul_div,div_lt_iff₀ p]
  exact (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ r.2 r.1.le (by decide : (2:ℕ) ≠ 0))
    (M.bendRate_pos p)).trans_le j

/-- First choose a time and a physical displacement. Then pass to large
periods and fine cutoffs. No margin is lost to a later comparator. -/
theorem strong_boxes (a : i ∈ side timeAxis) :
    ∃ᶠ n in atTop, ∃ s ∈ Ioo 0 (stamp n+2),
      s^2/stamp n * M.bendRate (stamp n) ∈ Ioo (3/5:ℝ) 12 ∧
      ∀ᶠ b in latticeLimit, M.lateral b n i s < -(M.reading b n / 15000) := by
  refine (M.stable_often.and_eventually (stamp_limit.eventually
    (eventually_ge_atTop 100))).mono ?_
  rintro n ⟨h,q⟩
  obtain ⟨s,r,v,y⟩ := M.strong_at a q h
  exact ⟨s,r,v,(M.lateral_limit a n s).eventually_lt ((M.reading_limit n).div_const _).neg y⟩

/-- A weak lower bound suffices on a single spatial axis. At each
separation and each tested radius it can hold on its own cofinal
set of periods and cutoffs. -/
def TailFloor (i : Axis) (D : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ s ∈ Ioo 0 (stamp n+2), D < s^2/stamp n →
    ∃ᶠ b in latticeLimit, -(M.reading b n / 15000) ≤ M.lateral b n i s

theorem crossing_of_floor (a : i ∈ side timeAxis) (h : M.TailFloor i D) :
    ∃ᶠ x in lateBoxes, M.Crosses D x := by
  intro e
  obtain ⟨n,⟨s,r,_,k⟩,u,v⟩ := (M.strong_boxes a |>.and_eventually
    (h.and (eventually_curry_iff.mp e))).exists
  have q : s^2/stamp n ≤ D := by
    by_contra! b
    exact (u s r b) (k.mono fun _ j => j.not_ge)
  have p := (M.reading_limit n).eventually (lt_mem_nhds (M.level_pos n))
  obtain ⟨b,c,d,f⟩ := (k.and (v.and p)).exists
  rw [lateral,dif_pos a] at c
  apply d
  refine ⟨_,_,?_,c.le.trans (neg_nonpos.mpr (div_nonneg (le_of_lt f) (by norm_num)))⟩
  rwa [norm_smul,axis_norm,mul_one,Real.norm_eq_abs,sq_abs]

theorem gap_of_floor (a : i ∈ side timeAxis) (h : M.TailFloor i D) :
    let Δ := lowerRoot/D/8000000
    0 < Δ ∧ Disjoint M.spectrum (Ioo 0 Δ) :=
  M.gap_of_crossing (M.crossing_of_floor a h)

theorem strong_escape (a : i ∈ side timeAxis) (h : M.energyRate = 0) (D : ℝ) :
    ∃ᶠ n in atTop, ∃ s ∈ Ioo 0 (stamp n+2), D < s^2/stamp n ∧
      ∀ᶠ b in latticeLimit, M.lateral b n i s < -(M.reading b n / 15000) := by
  have k := M.bendRate_limit.const_mul D
  rw [h,mul_zero] at k
  refine ((M.strong_boxes a).and_eventually (k.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 3/5)))).mono ?_
  rintro n ⟨⟨s,r,d,v⟩,e⟩
  exact ⟨s,r,lt_of_mul_lt_mul_right (lt_trans e d.1) (M.bendRate_pos (stamp_pos n)).le,v⟩

end MatchedModel

theorem matched_of_floor
    (h : ∀ G, ∃ M : MatchedModel G, ∃ i ∈ side timeAxis, ∃ D : ℝ, M.TailFloor i D) :
    MatchedGap := by
  apply matched_of_crossing
  intro G
  obtain ⟨M,i,a,D,k⟩ := h G
  exact ⟨M,D,M.crossing_of_floor a k⟩

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.strong_boxes
#print axioms WilsonPublicCheck.MatchedModel.strong_escape
#print axioms WilsonPublicCheck.MatchedModel.gap_of_floor
#print axioms WilsonPublicCheck.matched_of_floor
