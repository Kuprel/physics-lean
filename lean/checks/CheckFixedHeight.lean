import math.D3TwoHeights

/-! # The two-height prediction with all charges and heights specified -/
namespace FixedHeightChecks
noncomputable section
set_option autoImplicit false
open Theory.Giant.Sea Filter Topology

theorem half_density :
    Tendsto (fun N : ℕ => ((N/2:ℕ):ℝ)/N) atTop (𝓝 (1/2)) := by
  have t : Tendsto (fun N : ℕ => (1:ℝ)/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have p := (tendsto_const_nhds (x := (1/2:ℝ))).sub t
  rw [sub_zero] at p
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' p tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hn
    have v : (N:ℝ) ≤ 2*((N/2:ℕ):ℝ)+1 := by exact_mod_cast (show N ≤ 2*(N/2)+1 by omega)
    rw [le_div_iff₀ (by positivity : 0 < (N:ℝ)),sub_mul,div_mul_cancel₀ _ (by positivity)]
    linarith
  filter_upwards [eventually_gt_atTop 0] with N hn
  have v : 2*((N/2:ℕ):ℝ) ≤ N := by exact_mod_cast (show 2*(N/2) ≤ N by omega)
  rw [div_le_iff₀ (by positivity : 0 < (N:ℝ))]
  linarith

theorem predicted : ratioAt 2 (1/2) 1 2 = 81/256 := by
  norm_num [ratioAt,fraction]

theorem observed_limit :
    Tendsto (fun N => contrast N (N/2) 2 1 2) atTop (𝓝 (81/256)) := by
  rw [← predicted]
  exact contrast_limit (K := fun N => N/2) (.of_forall fun _ => Nat.div_le_self _ _)
    (Nat.tendsto_div_const_atTop (by decide)) half_density (by norm_num) le_rfl
    (by norm_num) (by norm_num)

theorem recovered_limit :
    Tendsto (fun N => infer 2 1 2 (contrast N (N/2) 2 1 2)) atTop (𝓝 (1/2)) :=
  inferred_limit (K := fun N => N/2) (.of_forall fun _ => Nat.div_le_self _ _)
    (Nat.tendsto_div_const_atTop (by decide)) half_density (by norm_num) le_rfl
    (by norm_num) (by norm_num)

theorem unique_limit {a : ℝ} (ha : a < 1) : ratioAt 2 a 1 2 = 81/256 ↔ a = 1/2 := by
  rw [← predicted]
  exact distinguish_ratio _ ha.le (by norm_num) (by norm_num) (by norm_num)

theorem rules_out_equal :
    ¬ Tendsto (fun N => contrast N (N/2) 2 1 2) atTop (𝓝 1) :=
  fun h => (by norm_num : (81:ℝ)/256 ≠ 1) (tendsto_nhds_unique observed_limit h)

#print axioms Theory.Husimi.concentration
#print axioms scan_control
#print axioms gain_bound
#print axioms fixed_height
#print axioms maximal_dark
#print axioms contrast_limit
#print axioms same_calibration
#print axioms inferred_limit
#print axioms observed_limit
#print axioms recovered_limit
#print axioms unique_limit
#print axioms rules_out_equal

end
end FixedHeightChecks
