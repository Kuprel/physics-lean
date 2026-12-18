import math.WilsonCurvature

/-!
# Fourth moments of translated insertions

A one-step translation can be effected by moving a factor of a
self-adjoint kernel from the right to the left. The fourth moments
are log-convex in the number of translations. Thus bounds at two
endpoints control every intermediate translate, even if their
number grows with the cutoff. No invertibility is needed.
-/

set_option autoImplicit false

namespace Theory.WilsonChain
noncomputable section
open WilsonPurity Set MeasureTheory ComplexConjugate

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

theorem glue_as_product (a b : Sheet X) : glue μ a b = product μ a (adj b) := by
  rw [product,adj_adj]

theorem trace_glue (a b : Sheet X) :
    diagonal μ (product μ (glue μ a b) (glue μ a b)) = cycle μ a b a b := by
  have u : adj (glue μ a b) = glue μ b a := by
    rw [glue_as_product,adj_product,adj_adj,← glue_as_product]
  rw [diagonal_product,u,cycle]

/-- The mixed cycle equals the fourth moment of the middle kernel. -/
theorem slide_cycle {w : Sheet X} (h : adj w = w) {x y z f : Sheet X}
    (u : product μ y w = product μ w x) (v : y = product μ f w)
    (e : z = product μ w f) :
    cycle μ x z x z = (fourth μ y : ℂ) := by
  let a := product μ x (adj f)
  have q : glue μ y y = product μ w a := by
    rw [glue_as_product,congrArg adj v,adj_product,h,← product_assoc,u,product_assoc]
  have s : glue μ x z = product μ a w := by
    rw [glue_as_product,e,adj_product,h,← product_assoc]
  rw [← cycle_self,← trace_glue,← trace_glue,q,s]
  simp only [product_assoc]
  rw [diagonal_swap μ w]
  simp only [product_assoc]

/-- Log-convexity, in a form that permits zero fourth moments. -/
theorem slide_logconvex {w : Sheet X} (h : adj w = w) {x y z f : Sheet X}
    (u : product μ y w = product μ w x) (v : y = product μ f w)
    (e : z = product μ w f) :
    fourth μ y ^ 2 ≤ fourth μ x * fourth μ z := by
  have b := cycle_bound μ x z x z
  rw [slide_cycle μ h u v e,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (fourth_nonneg μ y)] at b
  have p := mul_nonneg (fourth_nonneg μ x) (fourth_nonneg μ z)
  nlinarith only [b,p,sq_nonneg (fourth μ y - 0)]

/-- Midpoint convexity is convenient when only an upper bound is known. -/
theorem slide_convex {w : Sheet X} (h : adj w = w) {x y z f : Sheet X}
    (u : product μ y w = product μ w x) (v : y = product μ f w)
    (e : z = product μ w f) :
    2 * fourth μ y ≤ fourth μ x + fourth μ z := by
  nlinarith only [slide_logconvex μ h u v e, fourth_nonneg μ x, fourth_nonneg μ z,
    sq_nonneg (fourth μ x - fourth μ z)]

/-- A bound for unit steps can be used at a growing separation. -/
theorem telescope_fourth (q : ℕ → ℂ) {n : ℕ} {K : ℝ} (p : 0 ≤ K)
    (a : ∀ i, i < n → ‖q (i+1)-q i‖ ^ 4 ≤ K) :
    ‖q n - q 0‖ ^ 4 ≤ (n:ℝ)^4 * K := by
  let b := Real.sqrt (Real.sqrt K)
  have e : b ^ 4 = K := by
    rw [show 4 = 2*2 by decide,pow_mul]
    exact (congrArg (· ^ 2) (Real.sq_sqrt (Real.sqrt_nonneg K))).trans (Real.sq_sqrt p)
  have d : ‖q n - q 0‖ ≤ n * b := by
    induction n with
    | zero => simp
    | succ n ih =>
      have u : ‖q (n+1)-q n‖ ≤ b :=
        le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (Real.sqrt_nonneg _) ((a n (by omega)).trans_eq e.symm)
      rw [Nat.cast_succ,add_mul,one_mul,add_comm _ b]
      have t := dist_triangle (q (n+1)) (q n) (q 0)
      simp only [dist_eq_norm] at t
      exact t.trans (add_le_add u (ih (fun i r => a i (by omega))))
  exact (pow_le_pow_left₀ (norm_nonneg _) d 4).trans_eq (by rw [mul_pow,e])


end
end Theory.WilsonChain
