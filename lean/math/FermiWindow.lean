import Mathlib
import math.Irreducible

/-!
# The Fermi–Dirac window

The positive density K integrates to one. Its upper tail is exactly
the occupation of a level of scaled energy (E − μ)/(k_B T). Polynomial
moments of all orders converge by exponential domination.
-/
namespace Theory.FermiGas
noncomputable section
open MeasureTheory Real Filter Topology Set
open scoped ContDiff

def occupation (x : ℝ) := 1 / (1 + exp x)
def K (x : ℝ) := exp x / (1 + exp x)^2

theorem K_pos (x) : 0 < K x := by unfold K; positivity

theorem K_cont : Continuous K := by
  unfold K
  fun_prop (disch := intro x; positivity)

theorem K_even (x) : K (-x) = K x := by
  unfold K
  rw [exp_neg]
  field_simp
  ring

theorem K_decay (x : ℝ) : K x ≤ exp (-x) := by
  rw [← K_even,K]
  exact div_le_self (by positivity) (by nlinarith [exp_pos (-x)])

theorem moment_int (n : ℕ) : Integrable (fun x => |x|^n * K x) := by
  have hi : IntegrableOn (fun x : ℝ => x^n * exp (-x)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := (n:ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (p := 1) zero_lt_one (b := 1) zero_lt_one
  have hp : IntegrableOn (fun x => |x|^n * K x) (Ioi 0) := by
    apply hi.mono' (((continuous_abs.pow n).mul K_cont).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' := (show 0 < x from hx).le
    change ‖|x|^n * K x‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity : 0 ≤ |x|^n) (K_pos x).le),abs_of_nonneg hx']
    exact mul_le_mul_of_nonneg_left (K_decay x) (by positivity)
  have hn : IntegrableOn (fun x => |x|^n * K x) (Iic 0) := by
    apply (integrableOn_Iic_iff_integrableOn_Iio (by finiteness)).mpr
    have he : IntegrableOn (fun x => |x|^n * K x) (Ioi (-0)) := by simpa using hp
    simpa only [abs_neg,K_even] using he.comp_neg_Iio
  exact integrableOn_univ.mp (by simpa using hn.union hp)

theorem kernel_int : Integrable K := by simpa using moment_int 0

theorem occupation_deriv (x) : HasDerivAt occupation (-K x) x := by
  have h := (Real.hasDerivAt_exp x).const_add 1
  unfold occupation
  simpa [K,one_div,neg_div] using! h.inv (by positivity)

theorem occupation_limit : Tendsto occupation atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop 1 Real.tendsto_exp_atTop)

theorem tail (a : ℝ) : (∫ x in Ioi a, K x) = occupation a := by
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (a := a) (fun x _ => (occupation_deriv x).neg.congr_deriv (neg_neg _))
    kernel_int.integrableOn occupation_limit.neg
  simpa using he

theorem norm_K : (∫ x, K x) = 1 := by
  have he := integral_comp_neg_Ioi 0 K
  simp only [K_even,neg_zero] at he
  rw [← integral_add_compl measurableSet_Ioi kernel_int (s := Ioi 0),compl_Ioi,← he,tail]
  norm_num [occupation]

theorem mean_K : (∫ x, x * K x) = 0 := by
  have h := integral_neg_eq_self (fun x => x * K x) volume
  simp only [K_even,neg_mul,integral_neg] at h
  linarith


end
end Theory.FermiGas
