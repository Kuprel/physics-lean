import math.AdSConvergeStep
import math.AdSAnalyticAssembly

/-!
# Convergence of the formal solution of the regular Einstein–scalar system

`AdSSeriesSolution` constructs, for every real `c`, formal power series `psi c`, `chi c` in `t`
and `y` that solve the regular Einstein–scalar system with the data `Ψ = c`, `χ = 0` at `t = 0`.
This file proves that they converge for small `c` (`convergentSolution`): for `|c| ≤ 1/400000`
the series `psi c`, `chi c` and the metric series `A`, `δ`, `P`, `Mm` converge on the box
`|t| < 1/60000`, `|y| < 2`, and the coefficients of `1 - A` satisfy
`|coeff₂ (1 - A) m n| ≤ (1/400) · 30000ᵐ · (1/2)ⁿ`.

This is the statement `Theory.AdSAnalytic.ConvergentSolution`, which `AdSAnalyticAssembly` uses
as a hypothesis. The method is that of the Cauchy–Kovalevskaya theorem in the weighted norms of
Nagumo, Nirenberg and Nishida (`DoubleSeriesTame`): the induction on the power of `t` is in
`AdSConvergeStep`, the bounds for the metric series in `AdSConvergeDerived`.

Not proved here: anything for larger `c` or longer times, and anything about the sums as
functions. The constants are far from optimal.
-/
namespace Theory.AdSConverge
noncomputable section
set_option autoImplicit false

open Theory.DoubleSeries

/-- Convergence on a box gives convergence on a box with a shorter time. -/
theorem converges_mono_time {U : Formal} {τ τ' r : ℝ} (h : Converges U τ r) (hτ : τ' ≤ τ) :
    Converges U τ' r := by
  intro t r' ht ht' hr hr'
  exact h t r' ht (lt_of_lt_of_le ht' hτ) hr hr'

/-- A series that is tame for every cutoff, with the radius `4` and the rate `60000`, converges
on the box `|t| < 1/60000`, `|y| < 2`. -/
theorem converges_box {B : ℝ} {U : Formal} (h : ∀ M, Tame 60000 4 B M U) :
    Converges U (1 / 60000) 2 :=
  converges_mono_time (converges_of_tame h (ρ := 2) (by norm_num) (by norm_num)) (by norm_num)

/-- **Convergence of the formal solution.** For `|c| ≤ 1/400000` the formal solution `psi c`,
`chi c` and its metric series `A`, `δ`, `P`, `Mm` converge on the box `|t| < 1/60000`,
`|y| < 2`, and `|coeff₂ (1 - A) m n| ≤ (1/400) · 30000ᵐ · (1/2)ⁿ`. -/
theorem convergentSolution : Theory.AdSAnalytic.ConvergentSolution := by
  unfold Theory.AdSAnalytic.ConvergentSolution
  refine ⟨1 / 400000, by norm_num, fun c hc => ⟨1 / 60000, by norm_num, ?_⟩⟩
  have hall := hyp_all hc
  refine ⟨converges_box fun M => (hall M).psi, converges_box fun M => (hall M).chi,
    converges_box fun M => tame_A (hall M) hc, converges_box fun M => tame_δ (hall M),
    converges_box fun M => tame_P (hall M) hc, converges_box fun M => tame_Mm (hall M) hc,
    30000, by norm_num, by norm_num, fun m n => ?_⟩
  have h := (tame_one_sub_A (hall m) hc).coeff_le le_rfl (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (2 : ℝ) < 4) n
  have e : (60000 : ℝ) / (4 - 2) = 30000 := by norm_num
  rw [e] at h
  exact h

end
end Theory.AdSConverge
