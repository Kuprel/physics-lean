import math.BMNBESKernel

/-!
# Derivatives of a single summand in the normalized gamma phase
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Filter Topology Set

def atom (v : ℝ) := arctan v - v/(1+v^2)
def rate (v : ℝ) := 2*v^3/(1+v^2)^2
def sample (b : ℝ) (m : ℕ) := atom (b/((m:ℝ)+1))
def sampleRate (b : ℝ) (m : ℕ) := rate (b/((m:ℝ)+1))

variable {b v s : ℝ}

theorem atom_deriv (v : ℝ) : HasDerivAt atom (2*v^2/(1+v^2)^2) v := by
  have t := (hasDerivAt_arctan v).sub
    ((hasDerivAt_id' v).div (((hasDerivAt_id' v).pow 2).const_add 1) (show 1+v^2 ≠ 0 by positivity))
  convert! t using 1
  norm_num
  field_simp
  ring

theorem atom_nonneg (hv : 0 ≤ v) : 0 ≤ atom v :=
  derivative_bound (f := atom) (by simp [atom]) atom_deriv (fun _ => by positivity) hv

theorem atom_le (hv : 0 ≤ v) : atom v ≤ v^3 := by
  have h := offset_nonpos hv
  rw [offset] at h
  rw [atom,sub_le_iff_le_add]
  apply (sub_nonpos.mp h).trans
  field_simp
  nlinarith [show 0 ≤ v^5 by positivity]

theorem rate_nonneg (hv : 0 ≤ v) : 0 ≤ rate v := by unfold rate; positivity

theorem rate_le (hv : 0 ≤ v) : rate v ≤ 2*v^3 := by
  apply div_le_self (by positivity : 0 ≤ 2*v^3)
  exact one_le_pow₀ (by nlinarith : 1 ≤ 1+v^2)

theorem sample_bound (hb : 0 ≤ b) (m : ℕ) :
    ‖sample b m‖ ≤ b^3 * weight 3 m := by
  rw [Real.norm_eq_abs,sample,abs_of_nonneg (atom_nonneg (by positivity)),weight,
    ← mul_div_assoc,mul_one,← div_pow]
  exact atom_le (by positivity)

theorem rate_bound (hb : 0 ≤ b) (m : ℕ) :
    ‖sampleRate b m‖ ≤ 2*b^3 * weight 3 m := by
  rw [Real.norm_eq_abs,sampleRate,abs_of_nonneg (rate_nonneg (by positivity)),weight,
    ← mul_div_assoc,mul_one,mul_div_assoc,← div_pow]
  exact rate_le (by positivity)

theorem sample_sum (hb : 0 ≤ b) : Summable (sample b) :=
  Summable.of_norm_bounded ((weights (by decide : 1 < 3)).mul_left (b^3)) (sample_bound hb)

theorem rate_sum (hb : 0 ≤ b) : Summable (sampleRate b) :=
  Summable.of_norm_bounded ((weights (by decide : 1 < 3)).mul_left (2*b^3)) (rate_bound hb)

set_option maxHeartbeats 1000000 in
theorem sample_deriv (hb : 0 < b) (m : ℕ) :
    HasDerivAt (fun y => sample y m/y) ((sampleRate b m - sample b m)/b^2) b := by
  have k := (atom_deriv (b/((m:ℝ)+1))).comp b ((hasDerivAt_id' b).div_const ((m:ℝ)+1))
  convert! k.div (hasDerivAt_id' b) hb.ne' using 1
  simp only [sampleRate,sample,rate,Function.comp_apply]
  field_simp

set_option maxHeartbeats 1000000 in
theorem piece_deriv (hb : 0 < b) (m : ℕ) :
    HasDerivAt (fun y => piece y m/y) (-sample b m/b^2) b := by
  have k := (offset_deriv (b/((m:ℝ)+1))).comp b ((hasDerivAt_id' b).div_const ((m:ℝ)+1))
  convert! k.div (hasDerivAt_id' b) hb.ne' using 1
  simp only [Function.comp_apply,sample,offset,atom]
  field_simp
  ring

end
end Theory.PlaneWave.BES
