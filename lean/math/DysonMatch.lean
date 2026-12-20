import math.SchrodingerSeries

/-!
# Transport and stabilization of the vector Dyson series

A fixed unitary intertwining a time dependent generator transports every
ordered term and the convergent series. If the generator vanishes on
an interval, moving either endpoint through this interval leaves each
term unchanged. The series may have complex, non-self-adjoint sources.
-/
namespace Theory.SchrodingerMath.Series
noncomputable section
set_option autoImplicit false
open Set MeasureTheory

variable {H K : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K]
  [CompleteSpace H] [CompleteSpace K]
  {A : ℝ → H →L[ℂ] H} {B : ℝ → K →L[ℂ] K}

theorem term_map (U : H ≃ₗᵢ[ℂ] K) (matchA : ∀ t x, U (A t x) = B t (U x))
    (a : ℝ) (x : H) (k : ℕ) (t : ℝ) :
    U (term A a x k t) = term B a (U x) k t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [term, term]
    change U.toLinearIsometry _ = _
    rw [← LinearIsometry.intervalIntegral_comp_comm]
    apply intervalIntegral.integral_congr
    intro s _
    exact (matchA _ _).trans (congrArg (B s) (ih s))

theorem solution_map (U : H ≃ₗᵢ[ℂ] K) (h : Regular A)
    (matchA : ∀ t x, U (A t x) = B t (U x)) (a : ℝ) (x : H) (t : ℝ) :
    U (solution A a x t) = solution B a (U x) t := by
  have p := ((summable a x h t).hasSum.mapL U.toLinearIsometry.toContinuousLinearMap)
  change HasSum (fun k => U (term A a x k t)) (U (solution A a x t)) at p
  simp_rw [term_map U matchA] at p
  exact p.tsum_eq.symm

omit [CompleteSpace H] in
private theorem silent {a b : ℝ} (off : ∀ u ∈ uIcc a b, A u = 0) (f : ℝ → H) :
    (∫ u in a..b, A u (f u)) = 0 := by
  rw [← intervalIntegral.integral_zero (E := H) (μ := volume) (a := a) (b := b)]
  apply intervalIntegral.integral_congr
  intro u hu
  simp only [off u hu, zero_apply]

theorem term_start (h : Regular A) {a b : ℝ} (off : ∀ u ∈ uIcc a b, A u = 0)
    (x : H) (k : ℕ) (t : ℝ) : term A a x k t = term A b x k t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    have c := h.apply (term_cont b x h k)
    simp only [term, ih]
    rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable a b)
      (c.intervalIntegrable b t), silent off, zero_add]

theorem term_stop (h : Regular A) {b t : ℝ} (off : ∀ u ∈ uIcc b t, A u = 0)
    (a : ℝ) (x : H) (k : ℕ) : term A a x k b = term A a x k t := by
  cases k with
  | zero => rfl
  | succ k =>
    have c := h.apply (term_cont a x h k)
    simp only [term]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (c.intervalIntegrable a b) (c.intervalIntegrable b t), silent off, add_zero]

theorem term_stable (h : Regular A) {R S : ℝ} (off : ∀ u, R ≤ |u| → A u = 0)
    (hs : R ≤ S) (x : H) (k : ℕ) :
    term A (-S) x k S = term A (-R) x k R := by
  have left : ∀ u ∈ uIcc (-S) (-R), A u = 0 := by
    rw [uIcc_of_le (neg_le_neg hs)]
    exact fun u hu => off u (by linarith [hu.2, neg_le_abs u])
  have right : ∀ u ∈ uIcc R S, A u = 0 := by
    rw [uIcc_of_le hs]
    exact fun u hu => off u (hu.1.trans (le_abs_self _))
  rw [term_start h left, term_stop h right]

end
end Theory.SchrodingerMath.Series
