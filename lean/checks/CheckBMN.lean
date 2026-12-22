import math.BMNCurvature
import math.BMNExample

/-! # Two planar letters and two oppositely traveling bosons -/
namespace CheckBMN
noncomputable section
set_option autoImplicit false
open Theory.PlaneWave
open Filter Topology Real

theorem length_four (t b : ℝ) :
    TraceEnergy 2 t b ↔ b = 0 ∨ b = prediction 2 1 t := by
  rw [match_small,four_levels]

theorem first_harmonic {g : ℝ} (hg : 0 ≤ g) :
    Expansion (fun x => bulkShift x 1) 1 (-1/4) ∧
    Sphere.Response g 1 (-2*g) ∧
    Tendsto (fun J : ℕ => (J:ℝ)^2*(secondCoeff J 1 + 1/4))
      atTop (𝓝 (5/2+π^2/6)) := by
  refine ⟨?_,?_,?_⟩
  · simpa using string_expansion 1
  · rw [Sphere.response_iff hg (by decide)]
    simp
  · simpa [phaseSize] using second_rate 1

#print axioms metric_limit
#print axioms first_variation
#print axioms Mode.stationary_iff
#print axioms both_directions
#print axioms operators
#print axioms build_pair
#print axioms all_pairs
#print axioms first_pair
#print axioms bulk_bounds
#print axioms bulk_cubic
#print axioms representation
#print axioms planar
#print axioms contact
#print axioms length_eigen
#print axioms cancellation
#print axioms cubic_residual
#print axioms spectral_error
#print axioms trace_iff
#print axioms energy_interval
#print axioms four_levels
#print axioms chain_coupling
#print axioms string_coupling
#print axioms particle_expansion
#print axioms two_loop_match
#print axioms finite_comparison
#print axioms first_rate
#print axioms second_rate
#print axioms Sphere.metric
#print axioms Sphere.reduced
#print axioms Sphere.realizable
#print axioms Sphere.from_constraints
#print axioms Sphere.action_coordinates
#print axioms Sphere.free_energy
#print axioms Sphere.integrated_limit
#print axioms Sphere.ordered_basis
#print axioms Sphere.normal_operator
#print axioms Sphere.normal_extension
#print axioms Sphere.response_iff
#print axioms curvature_match
#print axioms after_curvature
#print axioms contact_matters
#print axioms length_four
#print axioms first_harmonic

end
end CheckBMN
