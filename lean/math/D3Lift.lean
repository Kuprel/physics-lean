import math.D3Phase
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Holomorphic gluing and flux quantization

Use the Hermitian norm given by the exponential of minus the
Kähler potential. Lift the transition function to the logarithm
plane. The modulus determines it up to one constant phase by
Liouville's theorem. Periodicity forces the real coefficient of
the symplectic form to be integral.
-/
namespace Theory.Giant
noncomputable section
set_option autoImplicit false
open Complex Set

def metric (a : ℝ) (z : ℂ) := Real.exp (-kahler a (‖z‖^2))

def Compatible (a : ℝ) (T : ℂ → ℂ) :=
  DifferentiableOn ℂ T {0}ᶜ ∧ ∀ z : ℂ, z ≠ 0 → metric a z * ‖T z‖^2 = metric a z⁻¹

theorem invert_log (z : ℂ) :
    Real.log (1 + ‖(exp z)⁻¹‖ ^ 2) = Real.log (1 + ‖exp z‖ ^ 2) - 2*z.re := by
  have p : 0 < ‖exp z‖ := norm_pos_iff.mpr (exp_ne_zero z)
  have e : 1 + ‖(exp z)⁻¹‖ ^ 2 = (1 + ‖exp z‖ ^ 2) / ‖exp z‖ ^ 2 := by
    rw [norm_inv]
    field_simp
    ring
  rw [e,Real.log_div (by positivity) (by positivity),Real.log_pow,norm_exp,Real.log_exp]
  norm_num

theorem lifted_metric (a : ℝ) (z : ℂ) :
    metric a (exp z) * ‖exp (a*z)‖^2 = metric a (exp z)⁻¹ := by
  rw [metric,metric,kahler,kahler,invert_log,norm_exp (a*z),mul_re,ofReal_re,ofReal_im,
    sq (Real.exp _),← Real.exp_add,← Real.exp_add]
  congr 1
  ring

variable {a : ℝ} {T : ℂ → ℂ}

theorem Compatible.lift_norm (h : Compatible a T) (z : ℂ) :
    ‖T (exp z) / exp (a*z)‖ = 1 := by
  have e := mul_left_cancel₀ (Real.exp_pos _).ne'
    ((h.2 _ (exp_ne_zero z)).trans (lifted_metric a z).symm)
  rw [norm_div,(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e]
  exact div_self (norm_ne_zero_iff.mpr (exp_ne_zero _))

theorem Compatible.lift (h : Compatible a T) (z : ℂ) :
    T (exp z) = T 1 * exp (a*z) := by
  let f : ℂ → ℂ := fun t => T (exp t) / exp (a*t)
  have d : Differentiable ℂ f := by
    have u : Differentiable ℂ (fun t => T (exp t)) :=
      fun t => (h.1.differentiableAt (isOpen_compl_singleton.mem_nhds
        (show exp t ∈ ({0}:Set ℂ)ᶜ from exp_ne_zero t))).comp t (differentiable_exp t)
    exact u.div (by fun_prop) (fun _ => exp_ne_zero _)
  have b : Bornology.IsBounded (range f) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1,?_⟩
    rintro _ ⟨t,rfl⟩
    exact (h.lift_norm t).le
  have e := d.apply_eq_apply_of_bounded b z 0
  change T (exp z) / exp (a*z) = _ at e
  exact (div_eq_iff (exp_ne_zero _)).mp (by simpa [f] using e)

theorem Compatible.unit (h : Compatible a T) : ‖T 1‖ = 1 := by
  simpa using h.lift_norm 0

theorem Compatible.integral (h : Compatible a T) : ∃ k : ℤ, a = k := by
  let p := 2 * (Real.pi:ℂ) * I
  have hp : p ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
    (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have he : exp p = 1 := exp_two_pi_mul_I
  have d : T 1 ≠ 0 := norm_ne_zero_iff.mp (h.unit.symm ▸ one_ne_zero)
  have e := h.lift p
  rw [he] at e
  have k : exp (a*p) = 1 := mul_left_cancel₀ d (e.symm.trans (mul_one _).symm)
  obtain ⟨n,hn⟩ := exp_eq_one_iff.mp k
  exact ⟨n,ofReal_injective (by rw [ofReal_intCast]; exact mul_right_cancel₀ hp hn)⟩

end
end Theory.Giant
