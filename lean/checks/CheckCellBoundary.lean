import math.DropletCellGain

/-! # The residual is observable even with a common gain at each rank -/
namespace CellBoundaryChecks
noncomputable section
set_option autoImplicit false
open Theory.Droplet Theory.Giant.Sea Theory.Giant.Comparison
open FiniteRank Filter Topology

theorem half_rate :
    (∀ᶠ N in atTop, 0 < powerError N (chargeAt (1/2) N) 2) ∧
    Tendsto (fun N => Real.log (powerError N (chargeAt (1/2) N) 2)/N) atTop
      (𝓝 ((Real.log 2 - 1)/2)) := by
  have p : (1/2:ℝ) ∈ Set.Ioc (0:ℝ) 1 := by norm_num
  have h : ∀ᶠ N in atTop, chargeAt (1/2) N ≤ N := .of_forall (charge_bound p.2)
  have e := charge_limit p.1.le
  refine ⟨(cell_eventually_below h p e le_rfl).mono (fun _ b => sub_pos.mpr b),?_⟩
  have x : -Flux.Position.rate (1-1/2) = (Real.log 2 - 1)/2 := by
    rw [Flux.Position.rate,show (1-1/2:ℝ) = 2⁻¹ by norm_num,Real.log_inv]
    ring
  rw [← x]
  exact cell_rate h p e le_rfl

theorem half_coefficient :
    Tendsto (fun N => powerError N (chargeAt (1/2) N) 2 /
      boundaryWeight N (chargeAt (1/2) N) 2) atTop (𝓝 (3/16)) := by
  have p : (1/2:ℝ) ∈ Set.Ioc (0:ℝ) 1 := by norm_num
  have h : ∀ᶠ N in atTop, chargeAt (1/2) N ≤ N := .of_forall (charge_bound p.2)
  have e := charge_limit p.1.le
  have t := (cell_leading h p e (le_rfl : 2 ≤ (2:ℕ))).mul (scaled_limit e 2)
  rw [show Flux.Position.factor (1-1/2) 2 / (2:ℕ) * (1-1/2)^2 = 3/16 by
    norm_num [Flux.Position.factor,Finset.sum_range_succ]] at t
  apply t.congr'
  filter_upwards [h,eventually_gt_atTop 0] with N b n
  have v := step_pos n b 2
  field_simp

theorem half_and_three_quarters (q : ℕ) (d : 2 ≤ q) :
    ∀ᶠ N in atTop, ¬ ∃ c : ℝ,
      c * ‖Cell.reading N (chargeAt (1/2) N) q‖^2 = ‖extremal N (chargeAt (1/2) N) q‖^2 ∧
      c * ‖Cell.reading N (chargeAt (3/4) N) q‖^2 = ‖extremal N (chargeAt (3/4) N) q‖^2 :=
  no_common_gain (.of_forall (charge_bound (by norm_num))) (.of_forall (charge_bound (by norm_num)))
    (charge_limit (by norm_num)) (charge_limit (by norm_num)) (by norm_num) (by norm_num)
    (by norm_num) d

#print axioms Flux.Position.share_drop
#print axioms Flux.Position.loss
#print axioms Flux.Position.poisson_rate
#print axioms projection_exponential
#print axioms projection_smaller
#print axioms boundary_dominates
#print axioms cell_leading
#print axioms cell_eventually_below
#print axioms cell_rate
#print axioms required_rate
#print axioms no_common_gain
#print axioms half_rate
#print axioms half_coefficient
#print axioms half_and_three_quarters

end
end CellBoundaryChecks
