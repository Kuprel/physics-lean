import math.FluxCalibrated

/-! # The vacuum standard and a prediction at one height -/
namespace DropletEdgeChecks
noncomputable section
set_option autoImplicit false
open Theory.Droplet Theory.Giant.Comparison Theory.Giant.Sea Filter Topology

theorem numbers :
    Tendsto (fun N => ‖matrixScan N (chargeAt (1/2) N) 2 1‖^2) atTop (𝓝 (32/6561)) ∧
    ∀ D : ℕ → ℂ → ℝ,
      (∀ᶠ N in atTop, Flux.Circular (Flux.cell N) ((chargeAt (1/2) N:ℝ)/N) (D N)) →
      Tendsto (fun N => ‖Edge.calibrated N 2 1 (D N)‖^2) atTop (𝓝 (32/6561)) := by
  have h := intensity_limits (by norm_num : (1/2:ℝ) ∈ Set.Ioc (0:ℝ) 1)
    (le_rfl : 2 ≤ (2:ℕ)) (by norm_num : (0:ℝ) < 1)
  rw [show intensity 2 (1/2) 1 = 32/6561 by norm_num [intensity]] at h
  exact h

theorem witness :
    Tendsto (fun N => ‖Edge.calibrated N 2 1 (Flux.giant N (chargeAt (1/2) N))‖^2)
      atTop (𝓝 (32/6561)) :=
  numbers.2 _ ((realized (by norm_num : (1/2:ℝ) ∈ Set.Ioc (0:ℝ) 1)).mono fun _ t => t.2)

theorem not_zero :
    ¬ Tendsto (fun N => ‖matrixScan N (chargeAt (1/2) N) 2 1‖^2) atTop (𝓝 0) :=
  fun h => (by norm_num : (32:ℝ)/6561 ≠ 0) (tendsto_nhds_unique numbers.1 h)

#print axioms Edge.dual_vectors
#print axioms Edge.orthogonal_modes
#print axioms Edge.transport
#print axioms Edge.dipole_zero
#print axioms Edge.charge
#print axioms Edge.moment_derivative
#print axioms Edge.monitor_derivative
#print axioms Edge.monitor_limit
#print axioms Edge.Canonical.light_energy
#print axioms Edge.Canonical.monitor_eq
#print axioms Edge.standard_model
#print axioms Edge.standard_unique
#print axioms Edge.standard_pos
#print axioms same_units
#print axioms absolute_match
#print axioms intensity_limits
#print axioms numbers
#print axioms witness
#print axioms not_zero

end
end DropletEdgeChecks
