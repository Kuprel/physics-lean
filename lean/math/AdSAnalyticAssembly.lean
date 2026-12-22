import math.AdSAnalyticSolves

/-!
# The assembly of the U32 lane, from two named hypotheses

This file puts the last steps of the U32 lane together, still conditionally. It takes two
hypotheses, both proved elsewhere and neither proved here:

* `hcal : ∀ τ, 0 < τ → EvalCalculus τ 2`: the calculus of sums of convergent double series on
  every box `|t| < τ`, `|y| < 2` (see `AdSAnalyticCalculus`);
* `ConvergentSolution`: the statement that for all small constants `c` the formal solution
  `psi c`, `chi c` of `AdSSeriesSolution` and its metric series converge on some box `|t| < τ`,
  `|y| < 2`, with a geometric bound on the coefficients of `1 - A`.

From these it derives, for the spherical Einstein–scalar system of
`UnsolvedTargets.AdSDynamics`:

* `exists_nontrivial_evolution_of`: for every `k` and `ε > 0` there is an evolution that solves
  the system up to a positive time `T`, has data of size `ε`, and has `A(T, x) < 1` somewhere;
* `concentration_of_one_le_of`: the statement of U32 for every `ε ≥ 1`;
* `concentration_iff_of`: U32 is equivalent to its restriction to `0 < ε < 1`.

All three are conditional on the two hypotheses. The solutions are one family of analytic
solutions, with the lowest linear mode as initial data, on a short time interval. The open
problem is the range `0 < ε < 1`, the instability of anti-de Sitter space. Nothing here touches
it.
-/
namespace Theory.AdSAnalytic
noncomputable section
set_option autoImplicit false
open Set
open Theory.DoubleSeries

/-- The statement of the convergence theorem for the formal solution, used here as a
hypothesis: for all constants `c` with `|c| ≤ c₀` there is a box `|t| < τ`, `|y| < 2` on which
`psi c`, `chi c`, `A`, `δ`, `P` and `Mm` converge, and the coefficients of `1 - A` are bounded by
`(1/400) bᵐ (1/2)ⁿ` with `b τ ≤ 1/2`. -/
def ConvergentSolution : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, |c| ≤ c₀ → ∃ τ : ℝ, 0 < τ ∧
    Converges (AdSSeries.psi c) τ 2 ∧ Converges (AdSSeries.chi c) τ 2 ∧
    Converges (AdSSeries.A (AdSSeries.psi c) (AdSSeries.chi c)) τ 2 ∧
    Converges (AdSSeries.δ (AdSSeries.psi c) (AdSSeries.chi c)) τ 2 ∧
    Converges (AdSSeries.P (AdSSeries.psi c) (AdSSeries.chi c)) τ 2 ∧
    Converges (AdSSeries.Mm (AdSSeries.psi c) (AdSSeries.chi c)) τ 2 ∧
    ∃ b : ℝ, 0 ≤ b ∧ b * τ ≤ 1 / 2 ∧
      ∀ m n : ℕ, |coeff₂ (1 - AdSSeries.A (AdSSeries.psi c) (AdSSeries.chi c)) m n| ≤
        1 / 400 * b ^ m * (1 / 2) ^ n

/-- **A nontrivial evolution, from the two hypotheses.** If the calculus of convergent double
series holds on the boxes `|t| < τ`, `|y| < 2` and the formal solution converges for small data,
then for every `k` and every `ε > 0` there are `T > 0` and an evolution that solves the system of
U32 up to `T`, has data of size `ε` in the derivatives of order at most `k`, and has
`A(T, x) < 1` at some `x` in `(0, π/2)`. -/
theorem exists_nontrivial_evolution_of (hcal : ∀ τ : ℝ, 0 < τ → EvalCalculus τ 2)
    (hconv : ConvergentSolution) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∃ s : UnsolvedTargets.AdSDynamics.Evolution, s.solves T ∧ s.small k ε ∧
      ∃ x ∈ Ioo (0 : ℝ) (Real.pi / 2), s.A (T, x) < 1 := by
  obtain ⟨c₀, hc₀, hfam⟩ := hconv
  have hc : 0 < min c₀ ε := lt_min hc₀ hε
  have habs : |min c₀ ε| = min c₀ ε := abs_of_pos hc
  obtain ⟨τ, hτ, hψ, hχ, hA, hδ, hP, hM, b, hb, hbτ, hsmall⟩ :=
    hfam (min c₀ ε) (habs.le.trans (min_le_left _ _))
  exact exists_evolution_of_converges hτ (hcal τ hτ) hψ hχ hA hδ hP hM hb hbτ hsmall hc.ne'
    (habs.le.trans (min_le_right _ _)) k

/-- **The statement of U32 for `ε ≥ 1`, from the two hypotheses.** -/
theorem concentration_of_one_le_of (hcal : ∀ τ : ℝ, 0 < τ → EvalCalculus τ 2)
    (hconv : ConvergentSolution) (k : ℕ) {ε : ℝ} (hε : 1 ≤ ε) :
    ∃ T : ℝ, 0 < T ∧ ∃ s : UnsolvedTargets.AdSDynamics.Evolution, s.solves T ∧ s.small k ε ∧
      ∃ x ∈ Ioo (0 : ℝ) (Real.pi / 2), s.A (T, x) < ε := by
  obtain ⟨T, hT, s, hs, hsm, x, hx, hlt⟩ :=
    exists_nontrivial_evolution_of hcal hconv k (lt_of_lt_of_le one_pos hε)
  exact ⟨T, hT, s, hs, hsm, x, hx, lt_of_lt_of_le hlt hε⟩

/-- **The open range of U32, from the two hypotheses.** The target `nonlinearAdSConcentration`
is equivalent to its restriction to `0 < ε < 1`. -/
theorem concentration_iff_of (hcal : ∀ τ : ℝ, 0 < τ → EvalCalculus τ 2)
    (hconv : ConvergentSolution) :
    UnsolvedTargets.nonlinearAdSConcentration ↔
      ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ T : ℝ, 0 < T ∧
        ∃ s : UnsolvedTargets.AdSDynamics.Evolution, s.solves T ∧ s.small k ε ∧
          ∃ x ∈ Ioo (0 : ℝ) (Real.pi / 2), s.A (T, x) < ε := by
  unfold UnsolvedTargets.nonlinearAdSConcentration
  constructor
  · intro h k ε h0 _
    exact h k ε h0
  · intro h k ε h0
    rcases lt_or_ge ε 1 with hlt | hge
    · exact h k ε h0 hlt
    · exact concentration_of_one_le_of hcal hconv k hge

end
end Theory.AdSAnalytic
