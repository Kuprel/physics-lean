import math.FluxSpacingPrediction

/-! # Calibration-independent tests of the theoretical signals -/
namespace FluxSpacingChecks
noncomputable section
set_option autoImplicit false
open Theory.Droplet Theory.Giant.Sea Theory.Giant.Comparison
open Theory.Giant.Comparison.Harmonics Filter Topology

theorem three_orders (a Y : ℝ) :
    9 * intensity 3 a Y ^ 2 = 8 * intensity 2 a Y * intensity 4 a Y := by
  norm_num [intensity]
  ring

theorem measured {A : ℕ → ℕ → ℂ} {a Y : ℝ}
    (e : ∀ j ≥ 2, Tendsto (fun N => ‖A N j‖^2) atTop (𝓝 (intensity j a Y))) :
    Tendsto (fun N => 9 * (‖A N 3‖^2)^2 - 8 * ‖A N 2‖^2 * ‖A N 4‖^2)
      atTop (𝓝 0) := by
  have t := (((e 3 (by decide)).pow 2).const_mul 9).sub
    (((e 2 le_rfl).const_mul 8).mul (e 4 (by decide)))
  rw [three_orders,sub_self] at t
  exact t

theorem fixed_measurements {a Y : ℝ} (ha : a ∈ Set.Ioc (0:ℝ) 1) (hy : 0 < Y) :
    Tendsto (fun N => 9 * (‖matrixScan N (chargeAt a N) 3 Y‖^2)^2 -
      8 * ‖matrixScan N (chargeAt a N) 2 Y‖^2 * ‖matrixScan N (chargeAt a N) 4 Y‖^2)
      atTop (𝓝 0) ∧
    Tendsto (fun N => 9 * (‖Flux.Position.probe N (chargeAt a N) 3 Y‖^2)^2 -
      8 * ‖Flux.Position.probe N (chargeAt a N) 2 Y‖^2 *
      ‖Flux.Position.probe N (chargeAt a N) 4 Y‖^2) atTop (𝓝 0) := by
  have t (j : ℕ) (u : 2 ≤ j) := quantum_power (.of_forall (charge_bound ha.2))
    (charge_limit ha.1.le) ha u hy
  exact ⟨measured (A := fun N j => matrixScan N (chargeAt a N) j Y) fun j h => (t j h).1,
    measured (A := fun N j => Flux.Position.probe N (chargeAt a N) j Y) fun j h => (t j h).2⟩

theorem four_to_six :
    Tendsto (fun N : ℕ => (N:ℝ)^2 * spacing (Harmonics.classical N (chargeAt (1/2) N)) 4)
      atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => (N:ℝ)^2 *
      (spacing (Flux.Position.quantized N (chargeAt (1/2) N)) 4 - Flux.cell N))
      atTop (𝓝 1) ∧
    Tendsto (fun N : ℕ => (N:ℝ)^2 *
      (spacing (extremal N (chargeAt (1/2) N)) 4 - Flux.cell N))
      atTop (𝓝 (-3)) := by
  have a : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by norm_num
  have h : ∀ᶠ N in atTop, chargeAt (1/2) N ≤ N := .of_forall (charge_bound a.2.le)
  have e := charge_limit a.1.le
  have t := matrix_spacing h e a (le_rfl : 4 ≤ (4:ℕ))
  rw [show Harmonics.second 4 (1/2) = -3 by norm_num [Harmonics.second]] at t
  exact ⟨classical_spacing h e a le_rfl,hole_spacing h e a le_rfl,t⟩

#print axioms Harmonics.gain
#print axioms fixed_spacing
#print axioms gap_error
#print axioms displaced
#print axioms matrix_expansion
#print axioms classical_spacing
#print axioms hole_spacing
#print axioms matrix_spacing
#print axioms Harmonics.leading
#print axioms fixed_measurements
#print axioms four_to_six

end
end FluxSpacingChecks
