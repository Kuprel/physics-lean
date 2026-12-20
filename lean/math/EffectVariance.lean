import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Fluctuations of positive contractions

A binary classical prediction bounds the squared vector error by the
absolute error in the expectation, even for an unsharp measurement.
-/
namespace Theory.DenseEffect
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {T : H →L[ℂ] H} {x : H} {u : ℝ}

theorem acts (h : ‖T‖ ≤ 1) (v : H) : ‖T v‖ ≤ ‖v‖ :=
  (T.le_of_opNorm_le h v).trans (one_mul _).le

theorem second_moment (p : T.IsPositive) (h : ‖T‖ ≤ 1)
    (v : ⟪x,T x⟫_ℂ = ↑u) : ‖T x‖^2 ≤ u := by
  have a := p.re_inner_nonneg_right (x - T x)
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, v,
    ← p.inner_left_eq_inner_right x (T x), map_sub, map_sub, map_sub,
    inner_self_eq_norm_sq, RCLike.re_to_complex, Complex.ofReal_re] at a
  have b := (re_inner_le_norm (𝕜 := ℂ) (T x) (T (T x))).trans
    (mul_le_mul_of_nonneg_left (acts h (T x)) (norm_nonneg _))
  linarith

theorem centered (p : T.IsPositive) (h : ‖T‖ ≤ 1) (hx : ‖x‖ = 1)
    (v : ⟪x,T x⟫_ℂ = ↑u) (b : ℝ) :
    ‖T x - (b:ℂ) • x‖^2 ≤ u - 2*b*u + b^2 := by
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, p.inner_left_eq_inner_right, v,
    ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re, norm_smul,
    hx, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  linarith [second_moment p h v]

theorem variance (p : T.IsPositive) (h : ‖T‖ ≤ 1) (hx : ‖x‖ = 1)
    (v : ⟪x,T x⟫_ℂ = ↑u) : ‖T x - (u:ℂ) • x‖^2 ≤ u * (1-u) := by
  linarith [centered p h hx v u]

theorem binary (p : T.IsPositive) (h : ‖T‖ ≤ 1) (hx : ‖x‖ = 1)
    (v : ⟪x,T x⟫_ℂ = ↑u) {b : ℝ} (hb : b = 0 ∨ b = 1) :
    ‖T x - (b:ℂ) • x‖^2 ≤ |u-b| := by
  apply (centered p h hx v b).trans
  rcases hb with rfl|rfl
  · simpa using le_abs_self u
  · linarith [neg_le_abs (u-1)]

end
end Theory.DenseEffect
