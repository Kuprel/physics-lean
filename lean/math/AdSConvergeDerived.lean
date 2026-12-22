import math.AdSSeriesSolution
import math.DoubleSeriesTameOps

/-!
# Tame bounds for the metric series of the regular Einstein–scalar system

`AdSSeriesSystem` defines, for formal series `Ψ χ` in `t` and `y`, the series `g`, `quad`, `e`,
`δ`, `P`, `Q`, `kt`, `a`, `Mm` and `A` of the regular Einstein–scalar system. This file bounds
them in the weighted norms of `DoubleSeriesTame`, with the radius `ρ₀ = 4`.

The hypothesis is `Hyp K ε M Ψ χ`: the three series `Ψ`, `∂_y Ψ` and `χ` are tame up to order
`M` in `t` with the same constant `ε`. Under it, and for `ε ≤ 1/400000` where stated:

* `g` is tame with `7 ε`; `quad`, `e`, `δ`, `kt`, `Mm` are tame with a number times `ε²`;
* `P`, `Q` are tame with `3`, `a` with `4`, `A` with `84`, `∂_y a` with `1`;
* `1 - A` is tame with `1/400`;
* the right-hand sides `a χ`, `∂_y (a χ)` and `8 a g + 4 y ∂_y (a g)` of the evolution equations
  for `Ψ`, `∂_y Ψ` and `χ` are tame after the loss of one derivative, with `112 ε`, `64 ε` and
  `14592 ε`.

All bounds hold up to the same order `M` as the hypothesis and do not depend on `K` or `M`. The
constants are far from optimal. Nothing here is about a particular pair `Ψ χ`, and nothing is
said about convergence (see `AdSConvergeSolution`).
-/
namespace Theory.AdSConverge
noncomputable section
set_option autoImplicit false

open Theory.DoubleSeries

/-! ## Helpers -/

section
variable {K ρ₀ B B' : ℝ} {M : ℕ} {U U' : Formal}

/-- Change the constant and the series of a tame bound along equalities. -/
theorem tcast (h : Tame K ρ₀ B M U) (hB : B = B') (hU : U = U') : Tame K ρ₀ B' M U' := by
  subst hB hU
  exact h

/-- Change the series along an equality and enlarge the constant. -/
theorem tle (h : Tame K ρ₀ B M U) (hU : U = U') (hB : B ≤ B') : Tame K ρ₀ B' M U' := by
  subst hU
  exact h.mono hB

/-- Change the constant and the series of a bound with loss along equalities. -/
theorem dcast (h : DTame K ρ₀ B M U) (hB : B = B') (hU : U = U') : DTame K ρ₀ B' M U' := by
  subst hB hU
  exact h

theorem tame_two_mul (h : Tame K ρ₀ B M U) : Tame K ρ₀ (2 * B) M (2 * U) :=
  tcast (h.add h) (by ring) (by ring)

theorem tame_three_mul (h : Tame K ρ₀ B M U) : Tame K ρ₀ (3 * B) M (3 * U) :=
  tcast ((h.add h).add h) (by ring) (by ring)

theorem tame_four_mul (h : Tame K ρ₀ B M U) : Tame K ρ₀ (4 * B) M (4 * U) :=
  tcast ((h.add h).add (h.add h)) (by ring) (by ring)

theorem tame_eight_mul (h : Tame K ρ₀ B M U) : Tame K ρ₀ (8 * B) M (8 * U) :=
  tcast (tame_two_mul (tame_four_mul h)) (by ring) (by ring)

theorem dTame_four_mul (h : DTame K ρ₀ B M U) : DTame K ρ₀ (4 * B) M (4 * U) :=
  dcast ((h.add h).add (h.add h)) (by ring) (by ring)

theorem tame_half_mul (h : Tame K ρ₀ B M U) : Tame K ρ₀ (B / 2) M (const (1 / 2) * U) :=
  tcast (h.const_mul (1 / 2))
    (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring) rfl

theorem tame_neg_half_mul (h : Tame K ρ₀ B M U) : Tame K ρ₀ (B / 2) M (const (-1 / 2) * U) :=
  tcast (h.const_mul (-1 / 2))
    (by rw [abs_of_neg (by norm_num : (-1 / 2 : ℝ) < 0)]; ring) rfl

end

/-- For `ε ≤ 1/400000` the square is at most `1/(1.6 · 10¹¹)`. -/
theorem sq_small {ε : ℝ} (h0 : 0 ≤ ε) (hε : ε ≤ 1 / 400000) :
    ε ^ 2 ≤ 1 / 160000000000 := by
  have h := mul_le_mul hε hε h0 (by norm_num : (0 : ℝ) ≤ 1 / 400000)
  rw [pow_two]
  linarith

/-- The constant of the exponentials `P` and `Q` is at most `3`. -/
theorem exp_small {ε : ℝ} (h0 : 0 ≤ ε) (hε : ε ≤ 1 / 400000) :
    Real.exp (7 * (1380750 * ε ^ 2)) ≤ 3 := by
  have h2 := sq_small h0 hε
  have h3 : 7 * (1380750 * ε ^ 2) ≤ 1 := by linarith
  exact (Real.exp_le_exp.mpr h3).trans Real.exp_one_lt_three.le

/-! ## The hypothesis -/

/-- The three series `Ψ`, `∂_y Ψ` and `χ` are tame up to order `M` in `t`, with the radius `4`
and the same constant `ε`. This is the induction hypothesis of the convergence proof. -/
structure Hyp (K ε : ℝ) (M : ℕ) (Ψ χ : Formal) : Prop where
  psi : Tame K 4 ε M Ψ
  dpsi : Tame K 4 ε M (dy Ψ)
  chi : Tame K 4 ε M χ

section
variable {K ε : ℝ} {M : ℕ} {Ψ χ : Formal}

theorem Hyp.nonneg (h : Hyp K ε M Ψ χ) : 0 ≤ ε := h.psi.B_nonneg

/-! ## The metric series -/

theorem tame_g (h : Hyp K ε M Ψ χ) : Tame K 4 (7 * ε) M (AdSSeries.g Ψ) :=
  tcast (h.dpsi.one_sub_Y_mul.sub (tame_two_mul h.psi)) (by ring) (by rfl)

theorem tame_quad (h : Hyp K ε M Ψ χ) : Tame K 4 (5523 * ε ^ 2) M (AdSSeries.quad Ψ χ) :=
  tcast ((tame_four_mul ((tame_g h).mul (tame_g h)).Y_mul).add
    (h.chi.mul h.chi).one_sub_Y_mul) (by ring) (by unfold AdSSeries.quad; ring)

theorem tame_e (h : Hyp K ε M Ψ χ) : Tame K 4 (690375 * ε ^ 2) M (AdSSeries.e Ψ χ) :=
  tcast (tame_quad h).one_sub_Y_mul.one_sub_Y_mul.one_sub_Y_mul (by ring)
    (by unfold AdSSeries.e; ring)

theorem tame_δ (h : Hyp K ε M Ψ χ) : Tame K 4 (1380750 * ε ^ 2) M (AdSSeries.δ Ψ χ) :=
  tcast (tame_neg_half_mul (tame_e h).J1) (by ring) (by rfl)

theorem tame_P (h : Hyp K ε M Ψ χ) (hε : ε ≤ 1 / 400000) : Tame K 4 3 M (AdSSeries.P Ψ χ) :=
  tle (tame_δ h).neg.exp (by rfl) (exp_small h.nonneg hε)

theorem tame_Q (h : Hyp K ε M Ψ χ) (hε : ε ≤ 1 / 400000) : Tame K 4 3 M (AdSSeries.Q Ψ χ) :=
  tle (tame_δ h).exp (by rfl) (exp_small h.nonneg hε)

theorem tame_kt (h : Hyp K ε M Ψ χ) (hε : ε ≤ 1 / 400000) :
    Tame K 4 (290000 * ε ^ 2) M (AdSSeries.kt Ψ χ) :=
  tle (tame_half_mul ((tame_P h hε).mul (tame_quad h).one_sub_Y_mul))
    (by unfold AdSSeries.kt; ring) (by linarith [sq_nonneg ε])

theorem tame_a (h : Hyp K ε M Ψ χ) (hε : ε ≤ 1 / 400000) : Tame K 4 4 M (AdSSeries.a Ψ χ) :=
  tle ((tame_P h hε).sub (tame_kt h hε).J2.Y_mul.one_sub_Y_mul.one_sub_Y_mul)
    (by unfold AdSSeries.a; ring) (by linarith [sq_small h.nonneg hε])

/-- The derivative `∂_y a = (1 - y)(1 + y) J2(kt)` is tame: no derivative is lost. -/
theorem tame_dy_a (h : Hyp K ε M Ψ χ) (hε : ε ≤ 1 / 400000) :
    Tame K 4 1 M (dy (AdSSeries.a Ψ χ)) :=
  tle (tame_kt h hε).J2.one_add_Y_mul.one_sub_Y_mul
    (by rw [AdSSeries.dy_a]; ring) (by linarith [sq_small h.nonneg hε])

theorem tame_Mm (h : Hyp K ε M Ψ χ) (hε : ε ≤ 1 / 400000) :
    Tame K 4 (12180000 * ε ^ 2) M (AdSSeries.Mm Ψ χ) :=
  tcast ((tame_Q h hε).mul (tame_kt h hε).J2).Y_mul (by ring)
    (by unfold AdSSeries.Mm; ring)

/-- `1 - A = (1 - y)² Mm` is tame with the constant `1/400`. -/
theorem tame_one_sub_A (h : Hyp K ε M Ψ χ) (hε : ε ≤ 1 / 400000) :
    Tame K 4 (1 / 400) M (1 - AdSSeries.A Ψ χ) :=
  tle (tame_Mm h hε).one_sub_Y_mul.one_sub_Y_mul
    (by rw [AdSSeries.one_sub_A]; ring) (by linarith [sq_small h.nonneg hε])

theorem tame_A (h : Hyp K ε M Ψ χ) (hε : ε ≤ 1 / 400000) : Tame K 4 84 M (AdSSeries.A Ψ χ) :=
  tcast ((tame_a h hε).mul (tame_Q h hε)) (by norm_num) (by rfl)

/-! ## The right-hand sides of the evolution equations -/

/-- The right-hand side `a χ` of the equation for `Ψ`. -/
theorem dTame_psiRhs (h : Hyp K ε M Ψ χ) (hε : ε ≤ 1 / 400000) :
    DTame K 4 (112 * ε) M (AdSSeries.a Ψ χ * χ) :=
  dcast ((tame_a h hε).mul h.chi).toDTame (by ring) rfl

/-- The right-hand side `∂_y (a χ) = ∂_y a · χ + a ∂_y χ` of the equation for `∂_y Ψ`. -/
theorem dTame_dy_psiRhs (h : Hyp K ε M Ψ χ) (hε : ε ≤ 1 / 400000) :
    DTame K 4 (64 * ε) M (dy (AdSSeries.a Ψ χ * χ)) :=
  dcast (((tame_dy_a h hε).mul h.chi).toDTame.add ((tame_a h hε).mul_dy h.chi)) (by ring)
    (AdSSeries.dy_mul (AdSSeries.a Ψ χ) χ).symm

/-- `∂_y g = (1 - y) ∂_y² Ψ - 3 ∂_y Ψ` is tame after the loss of one derivative. -/
theorem dTame_dy_g (h : Hyp K ε M Ψ χ) : DTame K 4 (27 * ε) M (dy (AdSSeries.g Ψ)) :=
  dcast (h.dpsi.dy.one_sub_Y_mul.sub (tame_three_mul h.dpsi).toDTame) (by ring)
    (AdSSeries.dy_g Ψ).symm

/-- `∂_y (a g) = ∂_y a · g + a ∂_y g` is tame after the loss of one derivative. -/
theorem dTame_dy_a_mul_g (h : Hyp K ε M Ψ χ) (hε : ε ≤ 1 / 400000) :
    DTame K 4 (520 * ε) M (dy (AdSSeries.a Ψ χ * AdSSeries.g Ψ)) :=
  dcast (((tame_dy_a h hε).mul (tame_g h)).toDTame.add ((tame_a h hε).mul_dTame (dTame_dy_g h)))
    (by ring) (AdSSeries.dy_mul (AdSSeries.a Ψ χ) (AdSSeries.g Ψ)).symm

/-- The right-hand side `8 a g + 4 y ∂_y (a g)` of the equation for `χ`. -/
theorem dTame_chiRhs (h : Hyp K ε M Ψ χ) (hε : ε ≤ 1 / 400000) :
    DTame K 4 (14592 * ε) M (8 * (AdSSeries.a Ψ χ * AdSSeries.g Ψ) +
      4 * Y * dy (AdSSeries.a Ψ χ * AdSSeries.g Ψ)) :=
  dcast ((tame_eight_mul ((tame_a h hε).mul (tame_g h))).toDTame.add
    (dTame_four_mul (dTame_dy_a_mul_g h hε).Y_mul)) (by ring) (by ring)

end

end
end Theory.AdSConverge
