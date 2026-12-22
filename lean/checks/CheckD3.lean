import math.D3Bridge
import math.D3Coherent
import math.D3Variation

/-!
# Checks for the spherical collective coordinate
-/
namespace D3Checks
noncomputable section
set_option autoImplicit false
open Theory Theory.Giant MatrixOscillator

theorem endpoint : Expanded 4 4 ∧ ¬ Expanded 4 5 := by
  rw [charge_range (by norm_num : (0:ℝ) < 4),charge_range (by norm_num : (0:ℝ) < 4)]
  norm_num

theorem phase : ¬ ∃ T, Compatible (3/2) T := by
  intro e
  obtain ⟨n,h⟩ := integrality (by norm_num : (0:ℝ) ≤ 3/2) e
  have p : 1 < n := by exact_mod_cast (show (1:ℝ) < n by linarith)
  have q : n < 2 := by exact_mod_cast (show (n:ℝ) < 2 by linarith)
  omega

theorem singleton : available 4 1 ∧ ¬ common 4 1 := by
  rw [available,charges,joint]
  norm_num

theorem first_missing :
    Quantized (↑(4:ℕ)) (fun z => z^4) ∧ ¬ Quantized (↑(4:ℕ)) (fun z => z^5) ∧
      Slater.single 4 4 ≠ 0 ∧ Slater.single 4 5 = 0 := by
  rw [exclusion,exclusion,← trace_test (by decide : 1 < 4),Slater.exclusion (by decide : 1 < 5),joint]
  decide

theorem half_size : expected 6 1 = 3 := by
  rw [moment_map]
  norm_num [height,fraction]

#print axioms pullback
#print axioms legendre
#print axioms saturates
#print axioms stationary
#print axioms phase_area
#print axioms prequantizable
#print axioms wavefunctions
#print axioms charges
#print axioms frame_gram
#print axioms mechanical
#print axioms trace_test
#print axioms spectrum_map

end
end D3Checks
