import math.DoubleSeriesEvalDeriv

/-!
# Smoothness of the sum of a convergent double power series

Let the formal series `U` converge on the box `|t| < τ`, `|y| < r` (in the sense of
`DoubleSeries.Converges`). This file proves that its sum `eval U` is smooth on the open box
(`contDiffOn_eval`).

The proof is an induction on the order of differentiability, for all convergent series at once:
by `hasFDerivAt_eval` the derivative of `eval U` on the box is a combination, with two fixed
linear maps, of the sums of the formal derivatives `dt U` and `dy U`, and these series converge
on the same box. Nothing is said about points on the boundary of the box, and analyticity is not
stated.
-/
namespace Theory.DoubleSeriesEval
noncomputable section
set_option autoImplicit false
open Set (Ioo)
open Theory.DoubleSeries

/-- The derivative of the sum at a point of the box. -/
theorem fderiv_eval {U : Formal} {τ r : ℝ} (hU : Converges U τ r) {z : ℝ × ℝ}
    (hz : z ∈ Ioo (-τ) τ ×ˢ Ioo (-r) r) :
    fderiv ℝ (eval U) z =
      eval (dt U) z • ContinuousLinearMap.fst ℝ ℝ ℝ +
        eval (dy U) z • ContinuousLinearMap.snd ℝ ℝ ℝ :=
  (hasFDerivAt_eval hU (abs_lt.mpr (Set.mem_prod.mp hz).1)
    (abs_lt.mpr (Set.mem_prod.mp hz).2)).fderiv

/-- The sum of a convergent series is `n` times continuously differentiable on the box, for
every natural `n`. -/
theorem contDiffOn_nat {τ r : ℝ} (n : ℕ) : ∀ U : Formal, Converges U τ r →
    ContDiffOn ℝ n (eval U) (Ioo (-τ) τ ×ˢ Ioo (-r) r) := by
  induction n with
  | zero =>
    intro U hU
    rw [Nat.cast_zero, contDiffOn_zero]
    intro z hz
    exact (hasFDerivAt_eval hU (abs_lt.mpr (Set.mem_prod.mp hz).1)
      (abs_lt.mpr (Set.mem_prod.mp hz).2)).continuousAt.continuousWithinAt
  | succ n ih =>
    intro U hU
    have hopen : IsOpen (Ioo (-τ) τ ×ˢ Ioo (-r) r) := isOpen_Ioo.prod isOpen_Ioo
    rw [Nat.cast_add_one, contDiffOn_succ_iff_fderiv_of_isOpen hopen]
    refine ⟨fun z hz => ?_, fun h => absurd h (WithTop.natCast_ne_top n), ?_⟩
    · exact (hasFDerivAt_eval hU (abs_lt.mpr (Set.mem_prod.mp hz).1)
        (abs_lt.mpr (Set.mem_prod.mp hz).2)).differentiableAt.differentiableWithinAt
    · have h1 := (ih (dt U) (conv_dt hU)).smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)
      have h2 := (ih (dy U) (conv_dy hU)).smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ)
      exact (h1.add h2).congr fun z hz => fderiv_eval hU hz

/-- The sum of a convergent series is smooth on the open box. -/
theorem contDiffOn_eval {U : Formal} {τ r : ℝ} (hU : Converges U τ r) :
    ContDiffOn ℝ (⊤ : ℕ∞) (eval U) (Ioo (-τ) τ ×ˢ Ioo (-r) r) :=
  contDiffOn_infty.mpr fun n => contDiffOn_nat n U hU

end
end Theory.DoubleSeriesEval
