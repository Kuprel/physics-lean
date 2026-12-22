import math.ChiralTraceLimit
import math.LatitudeBasis
import physics.ChiralNormalization

/-!
# Checks for the linearized scalar comparison
-/
namespace KaluzaKleinChecks
noncomputable section
set_option autoImplicit false
open Theory Theory.KaluzaKlein EnergyMultiplicities Module

theorem lowest :
    mass 2 .s = -4 ∧ mass 2 .t = 60 ∧
    energy (primary 0) = 2 ∧ charge (primary 0) = 2 := by
  rw [primary_energy,primary_charge]
  norm_num [mass,light,heavy]

theorem live_pair :
    ∃ p, Inside p ∧ Equations (potentialField (primary 0)) (metricField (primary 0)) p ∧
      potentialField (primary 0) p ≠ 0 ∧ metricField (primary 0) p ≠ 0 := by
  obtain ⟨p,hp,e⟩ := nontrivial (primary 0)
  exact ⟨p,hp,solutions _ hp,e⟩

theorem second_norm (N : ℕ) : pairing N 0 0 = 32*(N:ℂ)^2/9 := by
  rw [mode_norm,weight]
  push_cast
  ring

theorem degree_four :
    finrank ℂ (level protectedTime 4) =
      finrank ℂ (level (MatrixOscillator.matrixFlow 3) 4) + 1 := by
  simpa using excess 3

#print axioms Theory.KaluzaKlein.pullback
#print axioms angular_eigen
#print axioms lap_five
#print axioms admissible_spectrum
#print axioms solutions
#print axioms fixed_iff
#print axioms unique_saturated
#print axioms positive_gap
#print axioms Theory.KaluzaKlein.kernel
#print axioms no_intertwiner
#print axioms discrepancy
#print axioms capped_duality
#print axioms fock_kernel
#print axioms projected_image
#print axioms trace_limit

end
end KaluzaKleinChecks
