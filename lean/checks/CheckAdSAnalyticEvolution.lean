import math.AdSAnalyticEvolution

/-!
# Axiom check: an exact nontrivial solution of the U32 system

The three unconditional theorems of the lane and the links they rest on. Each axiom line must list
only `propext`, `Classical.choice` and `Quot.sound`.

The three statements are first restated here outside every namespace, with the definitions of
`UnsolvedTargets` written out by their root names. This fixes what was proved: the system, the
smallness of the data and the target proposition are the ones of `math/UnsolvedTargets.lean`, and
no other definition enters the statements.
-/

/-- For every `k` and `ε > 0`: a solution on `[0, T]` with `ε`-small data and `A(T, x) < 1`
somewhere. -/
example (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∃ s : _root_.UnsolvedTargets.AdSDynamics.Evolution,
      _root_.UnsolvedTargets.AdSDynamics.Evolution.solves s T ∧
      _root_.UnsolvedTargets.AdSDynamics.Evolution.small s k ε ∧
      ∃ x ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), s.A (T, x) < 1 :=
  Theory.AdSAnalytic.exists_nontrivial_evolution k hε

/-- The statement of U32 for `ε ≥ 1`. -/
example (k : ℕ) {ε : ℝ} (hε : 1 ≤ ε) :
    ∃ T : ℝ, 0 < T ∧ ∃ s : _root_.UnsolvedTargets.AdSDynamics.Evolution,
      _root_.UnsolvedTargets.AdSDynamics.Evolution.solves s T ∧
      _root_.UnsolvedTargets.AdSDynamics.Evolution.small s k ε ∧
      ∃ x ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), s.A (T, x) < ε :=
  Theory.AdSAnalytic.concentration_of_one_le k hε

/-- U32 is equivalent to its restriction to `0 < ε < 1`. -/
example :
    _root_.UnsolvedTargets.nonlinearAdSConcentration ↔
      ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ T : ℝ, 0 < T ∧
        ∃ s : _root_.UnsolvedTargets.AdSDynamics.Evolution,
          _root_.UnsolvedTargets.AdSDynamics.Evolution.solves s T ∧
          _root_.UnsolvedTargets.AdSDynamics.Evolution.small s k ε ∧
          ∃ x ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), s.A (T, x) < ε :=
  Theory.AdSAnalytic.concentration_iff

/-- The range `ε > 1` needs no solution but the vacuum; the new content is `ε = 1`, where a
solution with `A < 1` somewhere is required. This instance records the case `ε = 1`. -/
example (k : ℕ) :
    ∃ T : ℝ, 0 < T ∧ ∃ s : _root_.UnsolvedTargets.AdSDynamics.Evolution,
      _root_.UnsolvedTargets.AdSDynamics.Evolution.solves s T ∧
      _root_.UnsolvedTargets.AdSDynamics.Evolution.small s k 1 ∧
      ∃ x ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), s.A (T, x) < 1 :=
  Theory.AdSAnalytic.concentration_of_one_le k le_rfl

#print axioms Theory.AdSAnalytic.exists_nontrivial_evolution
#print axioms Theory.AdSAnalytic.concentration_of_one_le
#print axioms Theory.AdSAnalytic.concentration_iff
#print axioms Theory.AdSAnalytic.evalCalculus_two
#print axioms Theory.AdSConverge.convergentSolution
#print axioms Theory.DoubleSeriesEval.evalCalculus
#print axioms Theory.AdSAnalytic.solves_of_converges
#print axioms Theory.AdSAnalytic.exists_evolution_of_converges
#print axioms Theory.AdSRegular.evolution_solves
#print axioms Theory.AdSSeries.psi_equation
#print axioms Theory.AdSSeries.chi_equation
