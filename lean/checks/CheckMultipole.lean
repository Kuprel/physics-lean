import math.D3Scan
import math.D3SelectionRule

/-! # Positive-height reconstruction in the relative oscillator -/
namespace MultipoleChecks
noncomputable section
set_option autoImplicit false
open Theory Theory.Droplet.Multipole Theory.MatrixOscillator Theory.Giant.Sea Filter Topology

theorem trace_from_empty (n : ℕ) [NeZero n] (j : Fin (n-1)) :
    Tendsto (fun y => mode n (j.val+2) true y (filled n)) atTop
      (𝓝 (unitary n (matrixState [(j,true)]))) := by
  rw [match_word]
  exact Droplet.Multipole.word (j,true) []

theorem rank_four :
    Tendsto (measured 4 4 2 le_rfl) atTop (𝓝 (-75/4)) := by
  have h := far_field (N := 4) le_rfl 2
  rw [signed_three_point _ (by decide) (by decide)] at h
  norm_num [dressing,retained,Finset.sum_range_succ,Giant.Sea.term,Nat.descFactorial_succ] at h
  convert h using 2
  norm_num

theorem removed_charge (N : ℕ) (d : 3 ≤ N) :
    Tendsto (scan N 3 2) atTop (𝓝 0) := by
  rw [← (extinguished d (by decide : 2 ≤ 3) le_rfl).mpr rfl]
  exact scan_limit _ _ _

#print axioms formula
#print axioms regular
#print axioms axis_formula
#print axioms Droplet.Multipole.limit
#print axioms window_bound
#print axioms window_error
#print axioms particle_reading
#print axioms matrix_reading
#print axioms Droplet.Multipole.unique
#print axioms estimate
#print axioms strong
#print axioms Droplet.Multipole.word
#print axioms trace_from_empty
#print axioms incoming_light
#print axioms emission_vector
#print axioms rank_four
#print axioms scan_limit
#print axioms removed_charge
#print axioms scanned_orbit

end
end MultipoleChecks
