import math.FluxMaximal

/-! # Finite-rank tests after taking the far-field limit -/
namespace FluxRankChecks
noncomputable section
set_option autoImplicit false
open Theory.Droplet Theory.Giant.Sea Theory.Giant.Comparison FiniteRank Filter Topology

theorem rank_four :
    ‖extremal 4 4 2‖^2 = 10/123 ∧ Flux.far (Flux.giant 4 4) 4 2 = 0 := by
  refine ⟨?_,maximal_classical (by decide) le_rfl⟩
  rw [squared le_rfl (by decide) le_rfl]
  norm_num [strength,dressing,lightWeight,bare,retained,term,Finset.sum_range_succ,
    Finset.sum_Ico_eq_sum_range,Nat.ascFactorial,Nat.descFactorial,Nat.factorial]

theorem half_first :
    Tendsto (fun N : ℕ => (N:ℝ) * (‖extremal N (chargeAt (1/2) N) 2‖^2 -
      ‖Flux.far (Flux.giant N (chargeAt (1/2) N)) N 2‖^2)) atTop (𝓝 (3/4)) := by
  have a : (1/2:ℝ) ∈ Set.Ioc (0:ℝ) 1 := by norm_num
  have h := leading_difference (.of_forall (charge_bound a.2)) a.1 (charge_limit a.1.le)
    (le_rfl : 2 ≤ (2:ℕ)) ((realized a).mono fun _ t => t.2)
  rw [show firstTerm 2 (1/2) = 3/4 by norm_num [firstTerm]] at h
  exact h

theorem half_second :
    Tendsto (fun N : ℕ => (N:ℝ)^2 * (‖extremal N (chargeAt (1/2) N) 2‖^2 -
      stepPower N (chargeAt (1/2) N) 2)) atTop (𝓝 (1/8)) := by
  have a : (1/2:ℝ) ∈ Set.Ioc (0:ℝ) 1 := by norm_num
  have h := step_second (.of_forall (charge_bound a.2)) a.1 (charge_limit a.1.le)
    (le_rfl : 2 ≤ (2:ℕ))
  rw [show secondTerm 2 (1/2) = 1/8 by norm_num [secondTerm,traceCorrection,genusOne]] at h
  exact h

theorem changed_sign : secondTerm 5 (1/2) > 0 ∧ secondTerm 6 (1/2) < 0 := by
  norm_num [secondTerm,traceCorrection,genusOne]

theorem maximal :
    Tendsto (fun N : ℕ => (N:ℝ)^2 * ‖extremal N N 2‖^2) atTop (𝓝 1) := by
  have h := matrix_near_limit 0 (le_rfl : 2 ≤ (2:ℕ))
  norm_num [nearMax,Nat.ascFactorial] at h
  exact h

#print axioms Flux.far_hole
#print axioms Flux.far_limit
#print axioms retained_step
#print axioms top_negligible
#print axioms correction_rate
#print axioms FiniteRank.even
#print axioms trace_limit
#print axioms exact_split
#print axioms all_orders
#print axioms leading_difference
#print axioms strictly_larger
#print axioms step_second
#print axioms matrix_near_limit
#print axioms hole_near_limit
#print axioms rank_four
#print axioms half_first
#print axioms half_second
#print axioms changed_sign
#print axioms maximal

end
end FluxRankChecks
