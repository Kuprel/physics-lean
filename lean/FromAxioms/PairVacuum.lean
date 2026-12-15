import FromAxioms.ThermalCriterion

/-!
# A two-mode vacuum from the continued waves

Solve both oscillator annihilation equations in the number basis, including
the equations on the axes. This gives a normalizable vector, support on equal
occupations and a unique marginal distribution. The remaining field input is
which annihilators define the vacuum in the spacetime under study.
-/
namespace FromAxioms.PairVacuum
open Thermal Real
noncomputable section

abbrev Wave := ℕ → ℕ → ℂ

def factor (n : ℕ) : ℂ := Real.sqrt (n : ℝ)

def Killed (z : ℂ) (ψ : Wave) : Prop :=
  ∀ n m, factor (n+1) * ψ (n+1) m = z * (factor m * ψ n (m-1))

def Vacuum (z : ℂ) (ψ : Wave) : Prop := Killed z ψ ∧ Killed z (Function.swap ψ)

def pair (z c : ℂ) : Wave := fun n m => if n = m then z ^ n * c else 0

def marginal (ψ : Wave) (n : ℕ) : ℝ := ∑' m, ‖ψ n m‖ ^ 2

theorem pair_vacuum (z c : ℂ) : Vacuum z (pair z c) := by
  have h : Killed z (pair z c) := by
    intro n m
    cases m with
    | zero => simp [factor, pair]
    | succ m =>
      by_cases hn : n = m
      · subst m
        simp [pair, pow_succ]
        ring
      · simp [pair, hn]
  have sym : Function.swap (pair z c) = pair z c := by
    funext i j
    by_cases hij : i = j <;> simp [pair, Function.swap, hij, Ne.symm]
  exact ⟨h, by rwa [sym]⟩

private theorem pos (n : ℕ) : factor (n+1) ≠ 0 := by
  unfold factor
  exact_mod_cast (Real.sqrt_pos.2 (show 0 < ((n+1 : ℕ) : ℝ) by positivity)).ne'

theorem solve {z : ℂ} {ψ : Wave} (h : Vacuum z ψ) : ψ = pair z (ψ 0 0) := by
  funext n m
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp [pair]
    | succ m =>
      apply mul_left_cancel₀ (pos m)
      simpa [Function.swap, pair, factor] using h.2 m 0
  | succ n ih =>
    apply mul_left_cancel₀ (pos n)
    rw [h.1 n m, (pair_vacuum _ _).1 n m, ih]

theorem marginal_pair (z c : ℂ) (n : ℕ) :
    marginal (pair z c) n = ‖c‖ ^ 2 * (‖z‖ ^ 2) ^ n := by
  unfold marginal
  rw [tsum_eq_single n]
  · simp [pair, mul_pow, ← pow_mul, mul_comm]
  · intro m hm
    simp [pair, Ne.symm hm]

def ratio (x μ : ℝ) :=
  ((-x : ℝ) : ℂ) ^ (Complex.I * (μ : ℂ)) / (x : ℂ) ^ (Complex.I * (μ : ℂ))

theorem norm_ratio {x : ℝ} (hx : 0 < x) (μ : ℝ) :
    ‖ratio x μ‖ ^ 2 = exp (-(2 * π * μ)) := by
  rw [ratio, norm_div, Unruh.norm_cpow_I_of_pos x μ hx, div_one,
    Unruh.mode_weight_ratio x μ hx, Unruh.norm_cpow_I_of_pos x μ hx, one_pow, mul_one]


/-- Existence, normalization and uniqueness of the entire observed spectrum.
There is no assumption about the probability of adjacent occupations. -/
theorem spectrum (x μ : ℝ) (hx : 0 < x) (hm : 0 < μ) :
    (∃ ψ, Vacuum (ratio x μ) ψ ∧ HasSum (marginal ψ) 1) ∧
    ∀ ψ, Vacuum (ratio x μ) ψ → HasSum (marginal ψ) 1 →
      marginal ψ = modeWeight (2 * π * μ) ∧
      HasSum (fun n : ℕ => (n : ℝ) * marginal ψ n) (1 / (exp (2 * π * μ) - 1)) := by
  have hb : 0 < 2 * π * μ := by positivity
  constructor
  · let c : ℂ := Real.sqrt (1 - exp (-(2 * π * μ)))
    have hn : ‖c‖ ^ 2 = 1 - exp (-(2 * π * μ)) := by
      have hp : 0 < 1 - exp (-(2 * π * μ)) :=
        sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hb))
      unfold c
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt hp.le]
    refine ⟨_, pair_vacuum (ratio x μ) c, ?_⟩
    have h : marginal (pair (ratio x μ) c) = modeWeight (2 * π * μ) := by
      funext n
      rw [marginal_pair, hn, norm_ratio hx]
      rfl
    rw [h]
    exact (mode_sums hb).1
  · intro ψ hv hs
    apply ThermalCriterion.distribution x μ hx hm _ hs
    intro n
    rw [Unruh.mode_weight_ratio x μ hx, solve hv, marginal_pair, marginal_pair,
      norm_ratio hx, pow_succ]
    ring

end
end FromAxioms.PairVacuum

