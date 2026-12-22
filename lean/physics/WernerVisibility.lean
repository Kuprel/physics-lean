import math.WernerVisibility
import physics.BellEnumeration
import physics.WernerProjectors

/-!
# The projective visibility and the distinct POVM problem

The projective result includes a uniform modulus for rational approximation.
Enumeration is much too large to improve the numerical record. Determining
the value of the constant by an independent sharp evaluation remains open.
-/
namespace Theory.WernerLocality
open GrothendieckThree BellEnumeration NoisyBell Matrix Measurement
open scoped ComplexOrder
noncomputable section

def projectiveVisibility :=
  sSup {v : ℝ | v ∈ Set.Icc (0:ℝ) 1 ∧ ProjectorLocal (state v)}

/-- The visibility statement, with explicit algorithms in BellEnumeration. -/
theorem certified :
    projectiveVisibility = 1 / K ∧
    ∀ n, (lo n : ℝ) ≤ projectiveVisibility ∧ projectiveVisibility ≤ (hi n : ℝ) ∧
      hi n - lo n ≤ (1/2 : ℚ)^n := by
  have e : projectiveVisibility = 1 / K := visibility
  exact ⟨e, by rw [e]; exact enclose⟩

def povmVisibility := sSup {v : ℝ | v ∈ Set.Icc (0:ℝ) 1 ∧ POVMLocal (state v)}

theorem povm_le : povmVisibility ≤ projectiveVisibility := by
  rw [certified.1]
  let S := {v : ℝ | v ∈ Set.Icc (0:ℝ) 1 ∧ POVMLocal (state v)}
  change sSup S ≤ _
  rcases S.eq_empty_or_nonempty with h|h
  · have hk := K_bounds.1
    rw [h,Real.sSup_empty]
    positivity
  · exact csSup_le h fun _ hv => (projective_threshold hv.1.1).mp (restrict_projective hv.2)

end
end Theory.WernerLocality
