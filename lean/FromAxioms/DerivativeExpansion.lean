import FromAxioms.Scales

/-!
# Error of a two-derivative approximation

For a linear equation at a fixed momentum, divide out the common two-derivative
scale. Assume that each additional pair of derivatives contributes a factor q
and that the remaining linear operators have norm at most C. This includes a
finite expansion by taking all subsequent coefficients zero. The estimate is
absolute in this normalization, so it also applies when the leading term vanishes.
It gives no coefficient bound for a particular theory and assumes no exact cutoff.
-/

namespace FromAxioms.DerivativeExpansion

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- At order n the correction has 4 + 2n derivatives, before normalization. -/
def correction (A : ℕ → V →L[ℝ] V) (q : ℝ) (x : V) (n : ℕ) : V :=
  q ^ (n + 1) • A n x

/-- The geometric majorant establishes convergence as well as the error bound. -/
theorem error_bound [CompleteSpace V] (A : ℕ → V →L[ℝ] V) (x : V) {C q : ℝ}
    (hA : ∀ n, ‖A n‖ ≤ C) (hq : 0 ≤ q) (hlt : q < 1) :
    Summable (correction A q x) ∧
      ‖∑' n, correction A q x n‖ ≤ C * ‖x‖ * q / (1 - q) := by
  have major := (hasSum_geometric_of_lt_one hq hlt).mul_left (C * ‖x‖ * q)
  have bound (n : ℕ) : ‖correction A q x n‖ ≤ C * ‖x‖ * q * q ^ n := by
    rw [correction, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hq _)]
    have le := ((A n).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hA n) (norm_nonneg x))
    exact (mul_le_mul_of_nonneg_left le (pow_nonneg hq (n + 1))).trans_eq (by ring)
  rw [div_eq_mul_inv]
  exact ⟨major.summable.of_norm_bounded bound, tsum_of_norm_bounded major bound⟩

/-- Use the length scale of a probe, then express the bound in terms of its energy.
The quantity s is the squared Planck energy. -/
theorem two_derivative_error [CompleteSpace V] (L : V →L[ℝ] V) (A : ℕ → V →L[ℝ] V) (x : V)
    {C G ℏ c E : ℝ} (hA : ∀ n, ‖A n‖ ≤ C)
    (hG : 0 < G) (hh : 0 < ℏ) (hc : 0 < c) (hE : 0 < E) (below : E ^ 2 < ℏ * c ^ 5 / G) :
    let q := (G * ℏ / c ^ 3) / (ℏ * c / E) ^ 2
    let s := ℏ * c ^ 5 / G
    Summable (correction A q x) ∧
      ‖(L x + ∑' n, correction A q x n) - L x‖ ≤ C * ‖x‖ * (E ^ 2 / s) / (1 - E ^ 2 / s) := by
  dsimp only
  rw [Scales.suppression_identity G ℏ c E hG hh hc hE, add_sub_cancel_left]
  exact error_bound A x hA (by positivity) ((div_lt_one (by positivity)).mpr below)

end

end FromAxioms.DerivativeExpansion
