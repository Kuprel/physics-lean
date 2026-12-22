import math.AdSAnalyticCalculus
import math.DoubleSeriesEvalMul
import math.DoubleSeriesEvalSmooth

/-!
# The calculus of sums of convergent double series, proved

`AdSAnalyticCalculus` collects in the structure `Theory.AdSAnalytic.EvalCalculus τ r` the facts
about sums of convergent double power series on the box `|t| < τ`, `|y| < r` that the assembly of
the analytic solution uses, as a hypothesis. This file proves that hypothesis for all real `τ` and
`r` (`evalCalculus`), from the modules `DoubleSeriesEvalSum`, `DoubleSeriesEvalMul`,
`DoubleSeriesEvalDeriv` and `DoubleSeriesEvalSmooth`:

* constants and `y` converge, and convergence is closed under sums, products and the two formal
  derivatives;
* on the box the sum of a constant is the constant, the sum of `y` is `y`, and the sum is
  additive and multiplicative on convergent series;
* the sum of a convergent series has the partial derivatives given by the formal derivatives,
  and it is smooth on the box;
* on `y = 0` and on `t = 0` the double sum is a single sum;
* a geometric bound on the coefficients gives the geometric bound on the sum.

These are the classical properties of absolutely convergent power series in two real variables
(Abel's lemma, the Cauchy product, termwise differentiation). No sign condition on `τ` and `r` is
needed: for `τ ≤ 0` or `r ≤ 0` the box is empty and convergence is an empty condition. This file
does not say that any particular series converges, and it says nothing on the boundary of the
box.
-/
namespace Theory.DoubleSeriesEval
noncomputable section
set_option autoImplicit false
open Set (Ioo)
open Theory.DoubleSeries

/-- The calculus of sums of convergent double power series on the box `|t| < τ`, `|y| < r`: every
field of `Theory.AdSAnalytic.EvalCalculus τ r` holds. -/
theorem evalCalculus (τ r : ℝ) : Theory.AdSAnalytic.EvalCalculus τ r where
  conv_const := fun c => conv_const c τ r
  conv_Y := conv_Y τ r
  conv_add := fun _ _ hU hV => conv_add hU hV
  conv_mul := fun _ _ hU hV => conv_mul hU hV
  conv_dt := fun _ hU => conv_dt hU
  conv_dy := fun _ hU => conv_dy hU
  eval_const := fun c t y _ _ => eval_const c (t, y)
  eval_Y := fun t y _ _ => eval_Y (t, y)
  eval_add := fun _ _ hU hV t y ht hy =>
    eval_add hU hV (z := (t, y)) (abs_lt.mpr ht) (abs_lt.mpr hy)
  eval_mul := fun _ _ hU hV t y ht hy =>
    eval_mul hU hV (z := (t, y)) (abs_lt.mpr ht) (abs_lt.mpr hy)
  hasDerivAt_dt := fun _ hU _ _ ht hy => hasDerivAt_dt hU (abs_lt.mpr ht) (abs_lt.mpr hy)
  hasDerivAt_dy := fun _ hU _ _ ht hy => hasDerivAt_dy hU (abs_lt.mpr ht) (abs_lt.mpr hy)
  contDiffOn := fun _ hU => contDiffOn_eval hU
  eval_axis := fun U _ t _ _ => eval_axis U t
  eval_initial := fun U _ y _ _ => eval_initial U y
  abs_eval_le := fun _ _ _ _ _ _ _ ha hb hc _ _ h1 h2 => abs_eval_le ha hb hc h1 h2

/-- The same statement in the form with positive radii, for callers that carry these
hypotheses. They are not used. -/
theorem evalCalculus_of_pos {τ r : ℝ} (_hτ : 0 < τ) (_hr : 0 < r) :
    Theory.AdSAnalytic.EvalCalculus τ r :=
  evalCalculus τ r

end
end Theory.DoubleSeriesEval
