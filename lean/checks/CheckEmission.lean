import math.D3SelectionRule

/-!
# Centered trace insertions between projected columns
-/
namespace EmissionChecks
noncomputable section
set_option autoImplicit false
open Theory Theory.Giant Theory.Giant.Sea Filter Topology
open scoped InnerProductSpace

theorem raw_example :
    ⟪insertion 4 2 2 (by decide),boundary 4 4 le_rfl⟫_ℂ = -75/4 := by
  have h := signed_three_point (N := 4) le_rfl (by decide : 2 ≤ 4) (by decide)
  norm_num [dressing,retained,Finset.sum_range_succ,Sea.term,Nat.ascFactorial_succ,
    Nat.factorial,Nat.descFactorial_succ] at h
  rw [neg_div]
  exact h

theorem strength_example : ‖extremal 4 4 2‖^2 = 10/123 := by
  rw [squared le_rfl (by decide) (by decide)]
  norm_num [strength,dressing,retained,Finset.sum_range_succ,Sea.term,Nat.ascFactorial_succ,
    Nat.factorial,lightWeight,bare,Nat.descFactorial_succ,Finset.sum_Ico_eq_sum_range]

theorem suppressed (q : ℕ) (d : 2 ≤ q) :
    (∀ N ≥ q+2, extremal N N q ≠ 0) ∧ Tendsto (fun N => extremal N N q) atTop (𝓝 0) := by
  refine ⟨fun N h => ?_,maximal_emission d⟩
  rw [Ne,extinguished le_rfl (by omega) d]
  omega

#print axioms jump_column
#print axioms emission_factor
#print axioms project_jump
#print axioms Sea.transition
#print axioms signed_three_point
#print axioms raw_example
#print axioms light_norm
#print axioms light_bounds
#print axioms light_limit
#print axioms normalized_three_point
#print axioms extinguished
#print axioms strength_example
#print axioms extremal_limit
#print axioms suppressed
#print axioms rotating_scalar
#print axioms from_rotation
#print axioms mode_factor

end
end EmissionChecks
