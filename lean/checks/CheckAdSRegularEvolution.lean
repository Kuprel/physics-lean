import math.AdSRegularEvolution

/-!
# Check: from the regular Einstein–scalar system to the evolution of U32

Restates the main results of `AdSRegularInitial` and `AdSRegularEvolution` with every hypothesis
written out, and prints the axioms they depend on.

In every statement `F` is a solution of the regular system of `AdSRegularSystem` on a box
`|t| < τ`, `|y| < r` with `τ > 0` and `r > 1`, and the data at time zero are `Ψ(0, y) = c` and
`X(0, y) = 0` for `0 ≤ y ≤ 1`. None of the statements produces such a solution. The last example
shows that the vacuum is one, so the hypothesis `F.Solves τ r` can be met; the vacuum has `c = 0`
and `A = 1`, and it does not meet the hypotheses that make the conclusions strict.
-/

set_option autoImplicit false
open Theory.AdSRegular Set

/-- (1) A solution of the regular system gives an evolution of the target system that solves it
up to a positive time, has small data, and has `A < 1` somewhere at the final time. -/
example (F : Fields) {τ r c ε : ℝ} (hτ : 0 < τ) (hr : 1 < r) (h : F.Solves τ r)
    (hΨ : ∀ y ∈ Icc (0 : ℝ) 1, F.Ψ (0, y) = c) (hX : ∀ y ∈ Icc (0 : ℝ) 1, F.X (0, y) = 0)
    (hc : |c| ≤ ε) (hA : ∀ y ∈ Icc (0 : ℝ) 1, 99 / 100 ≤ F.A (0, y))
    (hne : ∃ y ∈ Ioo (0 : ℝ) 1, F.A (0, y) < 1) (k : ℕ) :
    ∃ T : ℝ, 0 < T ∧ ∃ s : UnsolvedTargets.AdSDynamics.Evolution, s.solves T ∧ s.small k ε ∧
      ∃ x ∈ Ioo (0 : ℝ) (Real.pi / 2), s.A (T, x) < 1 :=
  evolution_of_solves F hτ hr h hΨ hX hc hA hne k

/-- (2) If the constant `c` is not zero, the constraint equation forces `A(0, y) < 1` inside. -/
example (F : Fields) {τ r c : ℝ} (hτ : 0 < τ) (hr : 1 < r) (h : F.Solves τ r)
    (hΨ : ∀ y ∈ Icc (0 : ℝ) 1, F.Ψ (0, y) = c) (hX : ∀ y ∈ Icc (0 : ℝ) 1, F.X (0, y) = 0)
    (hc : c ≠ 0) : ∀ y ∈ Ioo (0 : ℝ) 1, F.A (0, y) < 1 :=
  lt_one_of_data F hτ hr h hΨ hX hc

/-- (3) The combination of (1) and (2): `c ≠ 0` replaces the point where `A(0, y) < 1`. -/
example (F : Fields) {τ r c ε : ℝ} (hτ : 0 < τ) (hr : 1 < r) (h : F.Solves τ r)
    (hΨ : ∀ y ∈ Icc (0 : ℝ) 1, F.Ψ (0, y) = c) (hX : ∀ y ∈ Icc (0 : ℝ) 1, F.X (0, y) = 0)
    (hc : |c| ≤ ε) (hA : ∀ y ∈ Icc (0 : ℝ) 1, 99 / 100 ≤ F.A (0, y)) (hc0 : c ≠ 0) (k : ℕ) :
    ∃ T : ℝ, 0 < T ∧ ∃ s : UnsolvedTargets.AdSDynamics.Evolution, s.solves T ∧ s.small k ε ∧
      ∃ x ∈ Ioo (0 : ℝ) (Real.pi / 2), s.A (T, x) < 1 :=
  evolution_of_data F hτ hr h hΨ hX hc hA hc0 k

/-- The constraint equation also bounds `A(0, y)` from both sides, for every constant `c`. -/
example (F : Fields) {τ r c : ℝ} (hτ : 0 < τ) (hr : 1 < r) (h : F.Solves τ r)
    (hΨ : ∀ y ∈ Icc (0 : ℝ) 1, F.Ψ (0, y) = c) (hX : ∀ y ∈ Icc (0 : ℝ) 1, F.X (0, y) = 0) :
    ∀ y ∈ Icc (0 : ℝ) 1, 1 - 4 * c ^ 2 ≤ F.A (0, y) ∧ F.A (0, y) ≤ 1 :=
  fun y hy => ⟨one_sub_le_of_data F hτ hr h hΨ hX y hy, le_one_of_data F hτ hr h hΨ hX y hy⟩

/-- So for `c ≠ 0` and `|c| ≤ 1/20` no hypothesis on `A` is needed. -/
example (F : Fields) {τ r c ε : ℝ} (hτ : 0 < τ) (hr : 1 < r) (h : F.Solves τ r)
    (hΨ : ∀ y ∈ Icc (0 : ℝ) 1, F.Ψ (0, y) = c) (hX : ∀ y ∈ Icc (0 : ℝ) 1, F.X (0, y) = 0)
    (hc : |c| ≤ ε) (hc0 : c ≠ 0) (hc1 : |c| ≤ 1 / 20) (k : ℕ) :
    ∃ T : ℝ, 0 < T ∧ ∃ s : UnsolvedTargets.AdSDynamics.Evolution, s.solves T ∧ s.small k ε ∧
      ∃ x ∈ Ioo (0 : ℝ) (Real.pi / 2), s.A (T, x) < 1 :=
  evolution_of_small_data F hτ hr h hΨ hX hc hc0 hc1 k

/-- The assembly: a solution of the regular system for every constant `0 < c ≤ c₀` gives, for
every `k` and every `ε > 0`, an evolution of the target with small data and `A < 1` somewhere at
a positive time. -/
example {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hfam : ∀ c : ℝ, 0 < c → c ≤ c₀ → ∃ F : Fields, ∃ τ r : ℝ, 0 < τ ∧ 1 < r ∧ F.Solves τ r ∧
      (∀ y ∈ Icc (0 : ℝ) 1, F.Ψ (0, y) = c) ∧ ∀ y ∈ Icc (0 : ℝ) 1, F.X (0, y) = 0)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∃ s : UnsolvedTargets.AdSDynamics.Evolution, s.solves T ∧ s.small k ε ∧
      ∃ x ∈ Ioo (0 : ℝ) (Real.pi / 2), s.A (T, x) < 1 :=
  exists_evolution_of_family hc₀ hfam k hε

/-- The construction behind (1): for any smooth map `θ` of the time axis into `(-τ, τ)` that is
the identity near every point of `[0, T]`, the fields read at `(θ t, sin² x)` solve the target
system up to time `T`. -/
example (F : Fields) {τ r T : ℝ} {θ : ℝ → ℝ} (h : F.Solves τ r) (hr : 1 < r)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hm : ∀ t, θ t ∈ Ioo (-τ) τ)
    (hid : ∀ t ∈ Icc (0 : ℝ) T, ∀ᶠ u in nhds t, θ u = u) :
    (evolution F θ h hr hθ hm).solves T :=
  evolution_solves h hr hθ hm hid

/-- The vacuum `Ψ = X = δ = 0`, `A = 1` solves the regular system on every box, so the hypothesis
`F.Solves τ r` can be met. -/
example (τ r : ℝ) :
    (⟨fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 0⟩ : Fields).Solves τ r := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact contDiffOn_const
    rcases List.mem_cons.1 hf with rfl | hf
    · exact contDiffOn_const
    rcases List.mem_cons.1 hf with rfl | hf
    · exact contDiffOn_const
    rcases List.mem_cons.1 hf with rfl | hf
    · exact contDiffOn_const
    · exact absurd hf List.not_mem_nil
  · intro t _
    exact ⟨rfl, rfl, rfl⟩
  · intro t _ y _
    exact one_pos
  · intro t _ y _
    simp [dt, dy, Fields.speed, Fields.flux, Fields.g, Fields.energy]

#print axioms Theory.AdSRegular.evolution_of_solves
#print axioms Theory.AdSRegular.lt_one_of_data
#print axioms Theory.AdSRegular.evolution_of_data
#print axioms Theory.AdSRegular.le_one_of_data
#print axioms Theory.AdSRegular.one_sub_le_of_data
#print axioms Theory.AdSRegular.evolution_of_small_data
#print axioms Theory.AdSRegular.exists_evolution_of_family
#print axioms Theory.AdSRegular.evolution_solves
#print axioms Theory.AdSRegular.evolution_small
#print axioms Theory.AdSRegular.exists_cutoff
