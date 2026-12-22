import math.TraceTime

/-!
# Checks at the rank threshold

The rank-two quartic is still a nonzero matrix state after the
single-particle sector at charge four has disappeared.
-/
namespace TraceExclusionChecks
noncomputable section
set_option autoImplicit false
open Theory.MatrixOscillator Theory.MatrixOscillator.Slater MvPolynomial

theorem at_rank_two : ‖single 2 2‖ ^ 2 = 6 := by
  rw [single_norm 2 (by decide)]
  norm_num [twoPoint,Nat.ascFactorial]

theorem at_rank_three : ‖single 3 3‖ ^ 2 = 40 := by
  rw [single_norm 3 (by decide)]
  norm_num [twoPoint,Nat.ascFactorial]

theorem at_rank_four : ‖single 4 4‖ ^ 2 = 5040 / 17 := by
  rw [single_norm 4 (by decide)]
  norm_num [twoPoint,Nat.ascFactorial]

theorem first_missing (n : ℕ) [NeZero n] :
    single n (n+1) = 0 := single_above (by omega)

theorem raw_quartic : productState 2 [4] ≠ 0 := by
  intro e
  have z := matrix_injective 2 (e.trans (map_zero _).symm)
  have a : tracesFor 2 [4] = 0 := congrArg Subtype.val z
  simp [tracesFor] at a
  have b : particlePower 2 4 = 0 := by rw [← restrict_power,a,map_zero]
  have k := congrArg (eval ![(1:ℂ),-1]) b
  norm_num [particlePower,mean,Fin.sum_univ_two] at k

theorem quartic_test :
    productState 2 [4] ≠ 0 ∧ productState 2 [4] ∈ multi 2 4 ∧ single 2 4 = 0 :=
  ⟨raw_quartic,raw_above (by decide),single_above (by decide)⟩

#print axioms dual_relative
#print axioms normalized_pair
#print axioms single_image
#print axioms trace_criterion
#print axioms single_norm
#print axioms exclusion
#print axioms single_correlation
#print axioms at_rank_four
#print axioms first_missing
#print axioms quartic_test

end
end TraceExclusionChecks
