import math.BMNModesBranches
import math.BMNUnitaryTail
import math.BMNDynamicsBorn

/-! # Pair mixing, cutoff dependence and the finite-band dictionary -/
namespace CheckBMNModes
noncomputable section
set_option autoImplicit false
open Theory.PlaneWave Filter Topology Real

theorem different_bases :
    Comparison.traceRate 1 1 0 = 0 ∧ Modes.transition 1 1 0 = -1/2 ∧
    Comparison.turn 1 1 0 = (√2+1)/4 := by
  have x : Comparison.traceRate 1 1 0 = 0 := by norm_num [Comparison.traceRate]
  have s : Modes.size 0 = 2 := by
    have h := Modes.size_sq 0
    norm_num [Modes.multiplicity] at h
    nlinarith [Modes.size_pos 0]
  have a : Modes.transition 1 1 0 = -1/2 := by
    rw [Modes.amplitude_formula (by norm_num),s]
    norm_num [Modes.size,Modes.multiplicity,frequency]
  refine ⟨x,a,?_⟩
  rw [Comparison.turn,x,a]
  norm_num [bulkEnergy,frequency]
  have k : √2-1 ≠ 0 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem first_tail :
    Tendsto (fun M : ℕ => Modes.iteration 1 1 M / ((M:ℝ)+1)^2) atTop (𝓝 (-9/8)) := by
  have a := Modes.iteration_rate (by norm_num : (0:ℝ)<1) 1
  have e : Modes.divergence 1 1 = 9/8 := by
    norm_num [Modes.divergence,Modes.tail,Modes.size,Modes.multiplicity,frequency,div_pow,
      mul_pow,Real.sq_sqrt]
  rw [e] at a
  simpa [neg_div] using a

#print axioms Modes.derivative_time
#print axioms Modes.derivative_space
#print axioms Modes.packet_deriv
#print axioms Modes.orthonormal
#print axioms Modes.complete
#print axioms Modes.ordering
#print axioms Modes.entry
#print axioms Modes.amplitude_formula
#print axioms Modes.transition_diag
#print axioms Modes.off_diagonal
#print axioms Modes.band_bound
#print axioms Modes.branch
#print axioms Modes.mixing_limit
#print axioms Modes.no_vector
#print axioms Modes.norm_rate
#print axioms Modes.norm_diverges
#print axioms Modes.bound2
#print axioms Modes.branch2
#print axioms Modes.any_level
#print axioms Modes.iteration_rate
#print axioms Modes.iteration_diverges
#print axioms Modes.cancellation
#print axioms Comparison.orthonormal
#print axioms Comparison.contact_formula
#print axioms Comparison.particle_rate
#print axioms Comparison.commuting
#print axioms Comparison.aligned_iff
#print axioms Comparison.band_dictionary
#print axioms Comparison.turn_rate
#print axioms Comparison.no_column
#print axioms Dynamics.complex_rate
#print axioms Dynamics.rest_limit
#print axioms Dynamics.time_bound
#print axioms Dynamics.dynamics_bound
#print axioms Dynamics.input_bound
#print axioms Dynamics.born_bound
#print axioms different_bases
#print axioms first_tail

end
end CheckBMNModes
