import math.FluxProbeComparison

/-! # The same finite-height predictions in the two quantum calculations -/
namespace HoleProbeChecks
noncomputable section
set_option autoImplicit false
open Theory.Droplet Theory.Droplet.Flux.Position
open Theory.Giant.Sea Theory.Giant.Comparison Filter Topology

theorem power :
    Tendsto (fun N => ‖matrixScan N (chargeAt (1/2) N) 2 1‖^2) atTop (𝓝 (32/6561)) ∧
    Tendsto (fun N => ‖probe N (chargeAt (1/2) N) 2 1‖^2) atTop (𝓝 (32/6561)) := by
  have a : (1/2:ℝ) ∈ Set.Ioc (0:ℝ) 1 := by norm_num
  have t := quantum_power (.of_forall (charge_bound a.2)) (charge_limit a.1.le) a
    (le_rfl : 2 ≤ (2:ℕ)) (by norm_num : (0:ℝ) < 1)
  rw [show intensity 2 (1/2) 1 = 32/6561 by norm_num [intensity]] at t
  exact t

theorem sign :
    (heightProfile 2 (1/2) 1).re < 0 ∧ 0 < (heightProfile 3 (1/2) 1).re := by
  norm_num [heightProfile,coefficientAt,attenuation,Theory.Giant.Sea.fraction,
    Complex.mul_re,Complex.neg_re,Complex.neg_im]

theorem third :
    Tendsto (fun N => probe N (chargeAt (1/2) N) 3 1) atTop
      (𝓝 (heightProfile 3 (1/2) 1)) ∧
    Tendsto (fun N => matrixScan N (chargeAt (1/2) N) 3 1) atTop
      (𝓝 (heightProfile 3 (1/2) 1)) := by
  have a : (1/2:ℝ) ∈ Set.Ioc (0:ℝ) 1 := by norm_num
  exact ⟨quantum_limit (.of_forall (charge_bound a.2)) (charge_limit a.1.le) a
    (by decide) (by norm_num),matrix_limit (.of_forall (charge_bound a.2))
    (charge_limit a.1.le) a (by decide) (by norm_num)⟩

#print axioms Flux.uniform_signal
#print axioms contractive
#print axioms stable
#print axioms focus_uniform
#print axioms truncation
#print axioms radial_rate
#print axioms focus_eq
#print axioms radial_limit
#print axioms Flux.Position.probe_limit
#print axioms quantum_match
#print axioms quantum_power
#print axioms arbitrary_states
#print axioms quantum_ratios
#print axioms power
#print axioms sign
#print axioms third

end
end HoleProbeChecks
