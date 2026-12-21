import math.MomentSharpTwo
import math.MomentSharpPlane
import math.MomentSharpRatio

/-!
# Checks for the optimal constants of moment approximation

`MomentSharpSpread` proves the spread inequality `A ≤ cosh ((a/b) arcosh B)` for moments of
finitely many atoms. `MomentSharpTwo` shows that the factor `2` of `MomentApproximation.two`
cannot be lowered. `MomentSharpRatio` shows that the ratio tolerance `3/5` obtained from `two` and
`three_fifths` cannot be lowered for the four readings of sketch 2. `MomentSharpPlane` shows that
no relative tolerance below one is universal for the two-variable ratio readings of sketch 3.
The examples restate the main results with the definitions unfolded.
-/
set_option autoImplicit false

open Theory.MomentSharp
open Theory.MomentApproximation (OrderedSlopes)
open Real Finset

/-- The spread inequality with `power` and `curve` unfolded. -/
example {κ : Type} [Fintype κ] {c x : κ → ℝ} (hc : ∀ k, 0 ≤ c k) (hx : ∀ k, 0 < x k)
    (h0 : 0 < ∑ k, c k) {a b : ℝ} (p : 0 < a) (q : a < b) :
    √((∑ k, c k * x k ^ (-a)) * ∑ k, c k * x k ^ a) / ∑ k, c k ≤
      cosh (a / b * arcosh (√((∑ k, c k * x k ^ (-b)) * ∑ k, c k * x k ^ b) / ∑ k, c k)) := by
  have h := (spreads hc hx (by rwa [power_zero]) p q).2.2
  rw [power_zero] at h
  exact h

/-- The factor two is optimal, for atoms indexed by any finite type. -/
example {F : ℝ} (hF : F < 2) :
    ∃ s M : Fin 5 → ℝ, StrictMono s ∧ (∀ i, 0 < M i) ∧ OrderedSlopes s (fun i => log (M i)) ∧
      ∀ (κ : Type) [Fintype κ] (a x : κ → ℝ), (∀ k, 0 ≤ a k) → (∀ k, 0 < x k) →
        ¬ ∀ j, M j ≤ ∑ k, a k * x k ^ s j ∧ ∑ k, a k * x k ^ s j ≤ F * M j := by
  obtain ⟨s, M, p, u, h, -, no⟩ := two_optimal.{0} hF
  exact ⟨s, M, p, u, h, no⟩

example (F : ℝ) :
    (∀ s M : Fin 5 → ℝ, StrictMono s → (∀ i, 0 < M i) →
      OrderedSlopes s (fun i => log (M i)) →
        ∃ a x : Fin 5 → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 < x i) ∧
          ∀ j, M j < ∑ i, a i * x i ^ s j ∧ ∑ i, a i * x i ^ s j < F * M j) ↔ 2 ≤ F :=
  factor_iff F

/-! ### Two variables -/

example (v : ℝ × ℝ) : length v = √(v.1 ^ 2 + v.2 ^ 2) := rfl
example : vec 0 = 0 := vec_zero
example {i : ℕ} (hi : i ≠ 0) : vec i = ((i : ℝ), 1) := vec_ne hi

/-- No universal tolerance in two variables, with `Fits`, `reading`, `data` and `moment`
unfolded. -/
example {δ : ℝ} (hδ : δ < 1) :
    ∃ (n : ℕ) (T : ℝ), 0 < T ∧ ∀ (κ : Type) [Fintype κ] (a x y : κ → ℝ) (g : ℕ → ℝ),
      (∀ k, 0 ≤ a k) → (∀ k, 0 < x k) → (∀ k, 0 < y k) →
      ¬ ∀ i ∈ Icc 1 n, ∀ j ∈ range (n + 1),
        (1 - δ) * (exp (T * length (vec i + vec j)) / exp (T * length (vec j))) ≤
            g i * ((∑ k, a k * (x k ^ (vec i + vec j).1 * y k ^ (vec i + vec j).2)) /
              ∑ k, a k * (x k ^ (vec j).1 * y k ^ (vec j).2)) ∧
          g i * ((∑ k, a k * (x k ^ (vec i + vec j).1 * y k ^ (vec i + vec j).2)) /
              ∑ k, a k * (x k ^ (vec j).1 * y k ^ (vec j).2)) ≤
            (1 + δ) * (exp (T * length (vec i + vec j)) / exp (T * length (vec j))) :=
  no_universal.{0} hδ

/-- The data are log-convex along every line. -/
example {T : ℝ} (hT : 0 ≤ T) (p d : ℝ × ℝ) (s : Fin 7 → ℝ) (hs : StrictMono s) :
    OrderedSlopes s (fun i => log (exp (T * length (p + s i • d)))) :=
  line_slopes hT p d hs

/-! ### Ratio readings -/

example (δ R R' : ℝ) : Near δ R R' ↔ (1 - δ) * R ≤ R' ∧ R' ≤ (1 + δ) * R := Iff.rfl
example : readNum 0 = 1 ∧ readNum 1 = 4 ∧ readNum 2 = 2 ∧ readNum 3 = 3 := by decide
example : readDen 0 = 0 ∧ readDen 1 = 3 ∧ readDen 2 = 1 ∧ readDen 3 = 2 := by decide
example : readGroup 0 = 0 ∧ readGroup 1 = 0 ∧ readGroup 2 = 1 ∧ readGroup 3 = 1 := by decide

example (δ : ℝ) : Universal δ ↔ 3 / 5 ≤ δ := universal_iff δ

#print axioms Theory.MomentSharp.spreads
#print axioms Theory.MomentSharp.curve_ratio
#print axioms Theory.MomentSharp.fit_bound
#print axioms Theory.MomentSharp.ratio_bound
#print axioms Theory.MomentSharp.fit_forces
#print axioms Theory.MomentSharp.two_optimal
#print axioms Theory.MomentSharp.factor_iff
#print axioms Theory.MomentSharp.limit_bound
#print axioms Theory.MomentSharp.gram
#print axioms Theory.MomentSharp.line_slopes
#print axioms Theory.MomentSharp.no_universal
#print axioms Theory.MomentSharp.ratio_readings
#print axioms Theory.MomentSharp.ratio_counterexample
#print axioms Theory.MomentSharp.universal_iff
#print axioms Theory.MomentSharp.ratio_readings_sharp
