import math.AdSAnalyticAssembly
import math.DoubleSeriesEvalCalculus
import math.AdSConvergeSolution

/-!
# An exact nontrivial solution of the Einstein–scalar system in anti-de Sitter space

The open target U32 (`UnsolvedTargets.nonlinearAdSConcentration`) concerns the spherically
symmetric Einstein equations with a real massless scalar field in five-dimensional anti-de Sitter
space. It asks, for every order `k` and every `ε > 0`, for a smooth solution whose initial data are
`ε`-small in the derivatives of order at most `k` and whose metric function `A` falls below `ε`
somewhere at some later time. For `ε > 1` the zero solution already does this. For `ε = 1` a
solution different from empty anti-de Sitter space is needed, and for `0 < ε < 1` the statement is
the instability conjecture of Bizoń and Rostworowski, which is open.

This file states the unconditional results of the lane. They are the first exact nontrivial
solutions of that system in this library:

* `exists_nontrivial_evolution`: for every `k` and every `ε > 0` there are a time `T > 0` and an
  evolution that solves the system on `[0, T]`, has `ε`-small data, and has `A(T, x) < 1` at some
  `x` in `(0, π/2)`;
* `concentration_of_one_le`: the statement of U32 holds for every `ε ≥ 1`;
* `concentration_iff`: U32 is equivalent to its restriction to `0 < ε < 1`.

The solutions are built by the Cauchy–Kovalevskaya method in the variable `y = sin² x`, in which
both ends of the interval are ordinary points. The data are a constant multiple `c` of the lowest
linear mode, with vanishing velocity; the solution is a power series in `t` and `y`
(`AdSSeriesSolution`) that converges for `|t| < τ`, `|y| < 2` (`AdSConvergeSolution`, by a
Nagumo-type induction in weighted norms); its sum solves the regular system (`AdSAnalyticSolves`,
with the calculus of convergent double series from `DoubleSeriesEvalCalculus`) and is carried back
to the coordinates of the target (`AdSRegularEvolution`).

What is not proved: anything about the range `0 < ε < 1`. The solutions exist on a short time
interval only, they stay close to empty anti-de Sitter space (`A ≥ 99/100`), and `A < 1` merely
says that they are not the vacuum. Nothing here bears on the formation of horizons or on the
instability of anti-de Sitter space.
-/
namespace Theory.AdSAnalytic
noncomputable section
set_option autoImplicit false
open Set

/-- The calculus of convergent double series on every box `|t| < τ`, `|y| < 2`. -/
theorem evalCalculus_two (τ : ℝ) (_hτ : 0 < τ) : EvalCalculus τ 2 :=
  Theory.DoubleSeriesEval.evalCalculus τ 2

/-- **An exact nontrivial solution.** For every order `k` and every `ε > 0` there are a time
`T > 0` and an evolution of the spherical Einstein–scalar system of U32 that solves the system
on `[0, T]`, has initial data of size at most `ε` in the derivatives of order at most `k`, and has
`A(T, x) < 1` at some `x` in `(0, π/2)`: it is not empty anti-de Sitter space. -/
theorem exists_nontrivial_evolution (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∃ s : UnsolvedTargets.AdSDynamics.Evolution, s.solves T ∧ s.small k ε ∧
      ∃ x ∈ Ioo (0 : ℝ) (Real.pi / 2), s.A (T, x) < 1 :=
  exists_nontrivial_evolution_of evalCalculus_two Theory.AdSConverge.convergentSolution k hε

/-- **U32 for `ε ≥ 1`.** The statement of the target holds for every `ε ≥ 1`. -/
theorem concentration_of_one_le (k : ℕ) {ε : ℝ} (hε : 1 ≤ ε) :
    ∃ T : ℝ, 0 < T ∧ ∃ s : UnsolvedTargets.AdSDynamics.Evolution, s.solves T ∧ s.small k ε ∧
      ∃ x ∈ Ioo (0 : ℝ) (Real.pi / 2), s.A (T, x) < ε :=
  concentration_of_one_le_of evalCalculus_two Theory.AdSConverge.convergentSolution k hε

/-- **The open range of U32.** The target `nonlinearAdSConcentration` is equivalent to its
restriction to `0 < ε < 1`. -/
theorem concentration_iff :
    UnsolvedTargets.nonlinearAdSConcentration ↔
      ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ T : ℝ, 0 < T ∧
        ∃ s : UnsolvedTargets.AdSDynamics.Evolution, s.solves T ∧ s.small k ε ∧
          ∃ x ∈ Ioo (0 : ℝ) (Real.pi / 2), s.A (T, x) < ε :=
  concentration_iff_of evalCalculus_two Theory.AdSConverge.convergentSolution

end
end Theory.AdSAnalytic
