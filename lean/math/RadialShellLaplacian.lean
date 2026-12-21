import math.RadialShellRecursion
import math.RadialShellFlow

/-!
# The radial Laplacian multiplies each shell by mass squared

This identity can be applied repeatedly to the original correlation.
All positive-time mass moments needed below are finite.
-/
namespace Theory.RadialShell
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real

variable {μ : Measure ℝ} {F : ℝ → ℝ} {n k : ℕ} {m E s t a : ℝ}

theorem moment_step (d : MassUV.Law F μ) (k n : ℕ) (p : 0 < t) :
    (2*(n:ℝ)+4)*moment μ k (n+1) t + (2*(n:ℝ)+3)*moment μ (k+2) n t =
      t*(t/(2*((n+1:ℕ):ℝ)+3)*moment μ k (n+1+1) t) := by
  rw [moment,moment,moment,← integral_const_mul,← integral_const_mul,
    ← integral_const_mul,← integral_const_mul,← integral_add
      ((moment_finite d k (n+1) p).const_mul _) ((moment_finite d (k+2) n p).const_mul _)]
  refine integral_congr_ae ?_
  filter_upwards [MassLaplace.supported.mp d.support] with m w
  rw [pow_add]
  linear_combination m^k * recursion n p w

def slope (μ : Measure ℝ) (k n : ℕ) (t : ℝ) :=
  t/(2*(n:ℝ)+3)*moment μ k (n+1) t

theorem first (d : MassUV.Law F μ) (k n : ℕ) (p : 0 < t) :
    HasDerivAt (moment μ k n) (-slope μ k n t) t := by
  rw [slope,← neg_mul,← neg_div]
  exact moment_diff d k n p

theorem second (d : MassUV.Law F μ) (k n : ℕ) (p : 0 < t) :
    HasDerivAt (slope μ k n)
      (-(moment μ (k+2) n t + (2*(n:ℝ)+3)/t * slope μ k n t)) t := by
  refine (((hasDerivAt_id' t).div_const (2*(n:ℝ)+3)).mul (first d k (n+1) p)).congr_deriv ?_
  have a := moment_step d k n p
  change 1/(2*(n:ℝ)+3)*moment μ k (n+1) t + t/(2*(n:ℝ)+3)*(-slope μ k (n+1) t) = _
  unfold slope
  rw [← mul_assoc ((2*(n:ℝ)+3)/t),div_mul_div_cancel₀ p.ne',
    div_self (by positivity),one_mul]
  field_simp at a ⊢
  linarith only [a]

end
end Theory.RadialShell
