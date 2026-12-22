import math.FluxQuantizedTest

/-! # Checks on quantum transitions of a translating hole -/
namespace HoleMotionChecks
noncomputable section
set_option autoImplicit false
open Theory.Droplet Theory.Giant.Sea Theory.Giant.Comparison FiniteRank Flux.Position
open Filter Topology

theorem four :
    0 < ‖quantized 4 4 2‖^2 ∧ ‖quantized 4 4 2‖^2 ≤ 1/16 ∧
      ‖quantized 4 4 2‖^2 < ‖extremal 4 4 2‖^2 := by
  have e : stepPower 4 4 2 = 1/16 := by
    rw [stepPower,numerator,Flux.quadratic_shape (Flux.cell_pos (by decide)),
      FiniteRank.scaled_eq (by decide) le_rfl]
    norm_num [Nat.ascFactorial]
  have h := nested_bound (show 4 ≤ (4:ℕ) from le_rfl) (by decide : 2 ≤ 4) le_rfl
  rw [e] at h
  refine ⟨?_,h,h.trans_lt ?_⟩
  · rw [nested_split le_rfl (by decide) le_rfl,e]
    exact mul_pos (by norm_num) (div_pos (share_pos (by decide) _) (share_pos (by decide) _))
  rw [squared le_rfl (by decide) le_rfl]
  norm_num [strength,dressing,lightWeight,bare,retained,term,Finset.sum_range_succ,
    Finset.sum_Ico_eq_sum_range,Nat.ascFactorial,Nat.descFactorial,Nat.factorial]

theorem half :
    Tendsto (fun N : ℕ => (N:ℝ)^2 * (‖extremal N (chargeAt (1/2) N) 2‖^2 -
      ‖quantized N (chargeAt (1/2) N) 2‖^2)) atTop (𝓝 (1/8)) := by
  have a : (1/2:ℝ) ∈ Set.Ioc (0:ℝ) 1 := by norm_num
  have h := nested_second (.of_forall (charge_bound a.2)) a (charge_limit a.1.le)
    (le_rfl : 2 ≤ (2:ℕ))
  rw [show secondTerm 2 (1/2) = 1/8 by norm_num [secondTerm,traceCorrection,genusOne]] at h
  exact h

theorem maximal :
    Tendsto (fun N : ℕ => (N:ℝ)^2 * ‖quantized N N 2‖^2) atTop (𝓝 1) := by
  have h := nested_near 0 (le_rfl : 2 ≤ (2:ℕ))
  norm_num [nearMax,Nat.ascFactorial] at h
  exact h

#print axioms Flux.one_cell
#print axioms units_eq
#print axioms valid_iff
#print axioms charge_eq
#print axioms Regular.unique
#print axioms wave_eigen
#print axioms Eigen.unique
#print axioms Eigen.above
#print axioms Regular.orthogonal
#print axioms Regular.power
#print axioms selection
#print axioms quantized_eq
#print axioms quantized_power
#print axioms share_anti
#print axioms ratio_rate
#print axioms nested_bound
#print axioms nested_rate
#print axioms nested_first
#print axioms nested_second
#print axioms nested_near
#print axioms four
#print axioms half
#print axioms maximal

end
end HoleMotionChecks
