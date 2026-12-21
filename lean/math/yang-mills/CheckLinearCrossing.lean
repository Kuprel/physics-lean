import CheckSpatialUniform
import math.WilsonCrossing

/-!
# Unconditional spatial sign changes in matched Wilson boxes

The first nonpositive response exists within distance 32 times the
physical time separation. The sharper square-root scale is the
remaining condition for the mass gap test.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory Set Filter Topology Real
noncomputable section
open YangMills WilsonLaplace WilsonInvariant WilsonAxes WilsonInvariant.Data
open Reflected

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {i : Axis} {n : ℕ}

theorem radial_power (x y : ℝ) (p : 0 < x) (e : x ≤ y) :
    M.radialData.Y y ≤ (x/y)^6*M.radialData.Y x := by
  rw [M.radial_excess (p.trans_le e),M.radial_excess p]
  exact (M.energy_power.choose_spec.2.2 x y p e).2

theorem second_strict (x : ℝ) (p : 0 < x) : 0 < M.radialData.second x :=
  add_pos_of_pos_of_nonneg (M.lap_strict p) (mul_nonneg (by positivity) (M.radialData.down _ p))

/-- The first sampled time at least three halves of the original one. -/
def comparisonIndex (n : ℕ) := (3*n+2)/2

theorem comparison_stamp (n : ℕ) :
    3/2*stamp n ≤ stamp (comparisonIndex n) ∧ stamp (comparisonIndex n) ≤ 3/2*stamp n + 1 := by
  have y : (3:ℝ)*n+1 ≤ 2*(comparisonIndex n:ℝ) := by
    exact_mod_cast (show 3*n+1 ≤ 2*comparisonIndex n by unfold comparisonIndex; omega)
  have z : 2*(comparisonIndex n:ℝ) ≤ 3*n+2 := by
    exact_mod_cast (show 2*comparisonIndex n ≤ 3*n+2 by unfold comparisonIndex; omega)
  unfold stamp
  constructor <;> linarith only [y,z]

theorem linear_margin (a : i ∈ side timeAxis) (p : 20 ≤ stamp n) :
    ∃ s ∈ Ioo 0 (32*stamp n),
      M.offAxis i n s < -(M.level (comparisonIndex n)/536870912) := by
  obtain ⟨s,h,k⟩ := Quartic.negative_increment M.data.density_balance M.data.density_positive
    M.data.density_anti M.density_limit (fun _ h => M.density_above h) M.covariant_density
      a p M.radial_power M.second_strict
  have z : M.level (comparisonIndex n) ≤ M.radialData.second (3/2*stamp n) := by
    rw [← M.level_eq]
    exact (M.radialData.curvature_bounds (stamp_pos _)).2.trans
      (M.radialData.second_falls (show 0 < 3/2*stamp n by linarith) (stamp_pos _)
        (comparison_stamp n).1)
  refine ⟨s,h,k.trans_le (neg_le_neg (div_le_div_of_nonneg_right z (by norm_num)))⟩

theorem linear_negative (a : i ∈ side timeAxis) (p : 20 ≤ stamp n) :
    ∃ s ∈ Ioo 0 (32*stamp n), M.offAxis i n s < 0 := by
  obtain ⟨s,b,k⟩ := M.linear_margin a p
  exact ⟨s,b,k.trans (neg_neg_of_pos (div_pos (M.level_pos _) (by norm_num)))⟩

/-- The comparator is also a reflected increment in the same finite box.
The factor is 2 to the power minus 29. -/
theorem box_margin (a : i ∈ side timeAxis) (p : 20 ≤ stamp n) :
    ∃ s ∈ Ioo 0 (32*stamp n), ∀ᶠ b in latticeLimit,
      M.lateral b n i s < -(M.reading b (comparisonIndex n)/536870912) := by
  obtain ⟨s,q,k⟩ := M.linear_margin a p
  have h : Tendsto (fun b => M.lateral b n i s) latticeLimit (𝓝 (M.offAxis i n s)) := by
    simp only [lateral,dif_pos a]
    exact M.response_limit n _
  exact ⟨s,q,h.eventually_lt ((M.reading_limit _).div_const _).neg k⟩

/-- This displacement can be chosen before taking either lattice limit. -/
theorem box_negative (a : i ∈ side timeAxis) (p : 20 ≤ stamp n) :
    ∃ s ∈ Ioo 0 (32*stamp n), ∀ᶠ b in latticeLimit, M.lateral b n i s < 0 := by
  obtain ⟨s,k,h⟩ := M.linear_negative a p
  refine ⟨s,k,?_⟩
  have y : Tendsto (fun b => M.lateral b n i s) latticeLimit (𝓝 (M.offAxis i n s)) := by
    simp only [lateral,dif_pos a]
    exact M.response_limit n _
  exact y.eventually (gt_mem_nhds h)

theorem linear_search (a : i ∈ side timeAxis) :
    ∀ᶠ x in lateBoxes, ∃ s ∈ Ioo 0 (32*stamp x.1), M.lateral x.2 x.1 i s < 0 := by
  apply eventually_curry_iff.mpr
  filter_upwards [stamp_limit.eventually (eventually_ge_atTop 20)] with n p
  obtain ⟨s,k,h⟩ := M.box_negative a p
  exact h.mono fun _ j => ⟨s,k,j⟩

def Crosses (D : ℝ) (x : ℕ × ℕ × ℕ) :=
  ∃ z, ∃ e : z timeAxis = 0, ‖z‖^2/stamp x.1 ≤ D ∧
    M.response x.2 x.1 (M.offset x.2 z e) ≤ 0

theorem crossing_linear :
    ∀ᶠ x in lateBoxes, M.Crosses (1024 * stamp x.1) x := by
  obtain ⟨i,a⟩ := Finset.card_pos.mp (by rw [card_side]; decide : 0 < (side timeAxis).card)
  filter_upwards [M.linear_search a] with x h
  obtain ⟨s,k,v⟩ := h
  rw [lateral,dif_pos a] at v
  refine ⟨_,_,?_,v.le⟩
  rw [norm_smul,axis_norm,mul_one,Real.norm_eq_abs,sq_abs,div_le_iff₀ (stamp_pos _)]
  linarith only [pow_le_pow_left₀ k.1.le k.2.le 2]

end MatchedModel
end
end WilsonPublicCheck

#print axioms Theory.WilsonInvariant.Data.sign_of_mass_drop
#print axioms Theory.WilsonInvariant.Data.negative_linear
#print axioms WilsonPublicCheck.MatchedModel.linear_margin
#print axioms WilsonPublicCheck.MatchedModel.box_margin
#print axioms WilsonPublicCheck.MatchedModel.linear_negative
#print axioms WilsonPublicCheck.MatchedModel.box_negative
#print axioms WilsonPublicCheck.MatchedModel.linear_search
#print axioms WilsonPublicCheck.MatchedModel.crossing_linear
