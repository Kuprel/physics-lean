import math.ResetPrincipal
import physics.ResetStress

/-!
# Removing the regulator before taking the stress derivative

Use the symmetric principal value. Since the vacuum kernel is odd,
subtracting the central value on a symmetric integration interval
does not affect any symmetric cutoff. Both the pulse and its first
derivative are Lipschitz on the required compact set.
-/
namespace Theory.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

theorem principal_flux (R : ℝ) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    (principal (pv R) rate v * pulse v - rate v * principal (pv R) pulse v) / mass =
      flux R v := by
  have hf (w : ℝ) (hw : w ∉ Ioc (0:ℝ) 1) : pulse w = 0 ∧ rate w = 0 := by
    by_cases he : w = 0
    · simp [he,pulse,q,rate]
    exact support (fun h => hw ⟨lt_of_le_of_ne h.1 (Ne.symm he),h.2⟩)
  have ht := principal_limit R rate_cont rate_control (fun w hw => (hf w hw).2) hv
  have hp := principal_limit R pulse_cont pulse_control (fun w hw => (hf w hw).1) hv
  apply tendsto_nhds_unique _ (reset_limit R (fun _ _ => 0) (fun _ => 0) 0 hv)
  apply (((ht.mul_const (pulse v)).sub (hp.const_mul (rate v))).div_const mass).congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact (differentiated (regular_cont R hd) (fun _ => 0) 0 0 hv).deriv.symm

end
end Theory.LocalReset
