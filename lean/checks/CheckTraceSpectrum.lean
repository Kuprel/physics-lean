import math.TowerDictionary
import math.TowerSeparation
import math.GiantExpansion

/-!
# Checks on the truncated tower, the first missing level and the signed series
-/
namespace TraceSpectrumChecks
noncomputable section
set_option autoImplicit false
open Theory Theory.MatrixOscillator Theory.MatrixOscillator.TraceBasis
open EnergyMultiplicities Module

theorem rank_two (p : ℕ) : count 2 p = if p % 2 = 0 then 1 else 0 := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    by_cases hp : 2 ≤ p
    · rw [count_split (n := 0) hp,count_one,ih (p-2) (by omega)]
      rw [show (p-2)%2 = p%2 by omega,ite_eq_right (show p ≠ 0 by omega),zero_add]
    · interval_cases p
      · exact count_zero _
      · rw [count_stable (n := 0) (by decide),count_one]

theorem four_at_three : finrank ℂ (level (matrixFlow 3) 4) = 1 ∧
    finrank ℂ (level tower 4) = 2 := by
  have h : finrank ℂ (level (matrixFlow 3) (↑(4:ℕ) : ℝ)) = 1 := by
    rw [matrix_count,count_split (n := 1) (by decide),
      count_stable (n := 1) (p := 1) (by decide),rank_two,rank_two]
    decide
  have e := mismatch 3
  rw [h] at e
  norm_num at h e
  exact ⟨h,e⟩

theorem first_error_at_eleven :
    PowerSeries.coeff 11 (Character.free * Character.partialSum 4 1 - Character.finite 4) =
      (-1:ℤ) := by
  simpa [Character.threshold] using Character.first_error (n := 4) (by decide) 1

theorem exact_to_ten {d : ℕ} (h : d ≤ 10) :
    PowerSeries.coeff d (Character.free * Character.partialSum 4 1) =
      finrank ℂ (level (particleFlow 4) d) := by
  rw [Character.exact_through (by decide) (by unfold Character.threshold; omega),
    Character.particle_coeff]

#print axioms realize_injective
#print axioms EnergyMultiplicities.level_iff
#print axioms matrix_count
#print axioms particle_count
#print axioms no_other_energy
#print axioms truncated_duality
#print axioms normalized_source
#print axioms mismatch
#print axioms uncut_error
#print axioms Character.product_formula
#print axioms Character.remove_first
#print axioms Character.giant_graviton
#print axioms Character.exact_through
#print axioms Character.first_error
#print axioms four_at_three
#print axioms first_error_at_eleven

end
end TraceSpectrumChecks
