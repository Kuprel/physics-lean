import math.NeutrinoEvolution

/-!
# Accuracy of the relativistic oscillation phase

Use a common positive momentum E and propagation time L. Subtract
the common energy and bound the difference between the exact
square-root dispersion and the standard oscillation formula.
-/
namespace Theory.Neutrino
open Matrix YukawaSpectrum
open scoped ComplexConjugate
noncomputable section

def energy (E m : ℝ) := Real.sqrt (E^2+m^2)
def lag (E m : ℝ) := energy E m - E

theorem remainder {E : ℝ} (he : 0 < E) (m : ℝ) :
    m^2/(2*E) - lag E m = m^4 / (2*E*(energy E m + E)^2) := by
  have hs : energy E m ^ 2 = E^2 + m^2 := Real.sq_sqrt (by positivity)
  have h : (energy E m - E)*(energy E m + E) = m^2 := by nlinarith
  have hn : 0 < energy E m + E := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) he
  rw [show m^4 = (m^2)^2 by ring,← h,lag]
  field_simp
  ring

theorem error {E : ℝ} (he : 0 < E) (m : ℝ) :
    |m^2/(2*E) - lag E m| ≤ m^4 / (8*E^3) := by
  have hs : E ≤ energy E m :=
    (Real.sqrt_sq he.le).symm.le.trans (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg m)))
  have hp : 0 < energy E m + E := by linarith
  rw [remainder he,abs_of_nonneg (by positivity)]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  calc
    _ = 2*E*(E+E)^2 := by ring
    _ ≤ _ := by gcongr

theorem phase_difference (x y : ℝ) :
    ‖phase x - phase y‖ = 2 * |Real.sin ((x-y)/2)| := by
  have e : phase x - phase y = (phase (x-y)-1)*phase y := by
    rw [sub_mul,one_mul,← phase_add,sub_add_cancel]
  rw [e,norm_mul,phase_norm,mul_one,phase,Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs,abs_mul,neg_div,Real.sin_neg,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]

theorem phase_bound (x y : ℝ) : ‖phase x - phase y‖ ≤ |x-y| := by
  rw [phase_difference]
  exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := (x-y)/2)) zero_le_two).trans
    (by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)

variable {n : ℕ} {U : Mat n}

theorem amplitude_error (hu : Uᴴ * U = 1) (m : Fin n → ℝ) {E : ℝ} (he : 0 < E)
    (L : ℝ) (α β : Fin n) :
    ‖flow (vacuum U m E) L β α -
      flow (hamiltonian U (fun i => lag E (m i))) L β α‖ ≤
    ∑ i, ‖U β i‖ * ‖U α i‖ * (m i ^ 4 / (8*E^3) * |L|) := by
  rw [vacuum,amplitude hu,amplitude hu,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub,norm_mul,norm_mul,RCLike.norm_conj]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (phase_bound _ _).trans ?_
  rw [← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (error he _) (abs_nonneg _)

theorem at_most_one (hu : Uᴴ * U = 1) (f : Fin n → ℝ) (L : ℝ) (α β : Fin n) :
    ‖flow (hamiltonian U f) L β α‖ ≤ 1 := by
  have h : prob (hamiltonian U f) L α β ≤ 1 := by
    rw [← normalized hu f L α]
    exact Finset.single_le_sum (f := prob (hamiltonian U f) L α)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ β)
  unfold prob at h
  nlinarith

theorem relativistic (hu : Uᴴ * U = 1) (m : Fin n → ℝ) {E : ℝ} (he : 0 < E)
    (L : ℝ) (α β : Fin n) :
    |prob (vacuum U m E) L α β -
      prob (hamiltonian U (fun i => energy E (m i))) L α β| ≤
    2 * ∑ i, ‖U β i‖ * ‖U α i‖ * (m i ^ 4 / (8*E^3) * |L|) := by
  have e : (fun i => energy E (m i)) = fun i => E + lag E (m i) :=
    funext fun _ => by unfold lag; ring
  rw [e,shift hu,prob,prob,sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _)
    (norm_nonneg _))]
  apply mul_le_mul _ ((abs_norm_sub_norm_le _ _).trans (amplitude_error hu m he L α β))
    (abs_nonneg _) zero_le_two
  unfold vacuum
  exact (add_le_add (at_most_one hu _ _ _ _) (at_most_one hu _ _ _ _)).trans (by norm_num)

end
end Theory.Neutrino
