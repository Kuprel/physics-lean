import math.HermiteLadder

/-!
# Rodrigues formula and Hermite normalization
-/
namespace Theory.Oscillator
open Complex MeasureTheory Filter Line CanonicalDomains SchwartzMap
open scoped InnerProductSpace Topology ContDiff Real ComplexConjugate
noncomputable section

variable {a : ℝ} (ha : 0 < a)

theorem vacuum_deriv (x : ℝ) :
    deriv (hermite ha 0) x = -(a:ℂ) * x * hermite ha 0 x := by
  have e := DFunLike.congr_fun (low_zero ha) x
  rw [lower_eq,add_apply,smul_apply,coord,D,derivCLM_apply,smul_eq_mul,zero_apply] at e
  linear_combination e

theorem rodrigues (n : ℕ) :
    iteratedDeriv n (fun x : ℝ => exp (-(a:ℂ)*(x:ℂ)^2)) =
      fun x => (-1:ℂ)^n * (hermite ha 0 x * hermite ha n x) := by
  induction n with
  | zero =>
    funext x
    rw [iteratedDeriv_zero,pow_zero,one_mul,vacuum,← exp_add]
    ring_nf
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext x
    have e := (((hermite ha 0).hasDerivAt x).mul
      ((hermite ha n).hasDerivAt x)).const_mul ((-1:ℂ)^n)
    refine e.deriv.trans ?_
    rw [vacuum_deriv,← step,raise_eq,sub_apply,smul_apply,coord,D,derivCLM_apply,smul_eq_mul,
      pow_succ]
    ring

theorem normalization (n : ℕ) :
    ⟪vector ha n,vector ha n⟫_ℂ =
    (2*(a:ℂ))^n * n.factorial * ⟪vector ha 0,vector ha 0⟫_ℂ := by
  induction n with
  | zero => simp
  | succ n ih =>
    unfold vector at *
    nth_rw 1 [← step]
    rw [adjoint,low_succ,map_smul,inner_smul_right,ih,Nat.factorial_succ,pow_succ]
    push_cast
    ring


end
end Theory.Oscillator
