import math.DoubleSeriesNormOps

/-!
# Tame formal double series

Let `U = ∑ uₘₙ tᵐ yⁿ` and `nrm ρ m U = ∑ₙ |uₘₙ| ρⁿ`. The series `U` is tame up to order `M`,
`Tame K ρ₀ B M U`, when for every `m ≤ M` and every radius `0 < ρ < ρ₀`

  `nrm ρ m U ≤ B Kᵐ / ((m+1)² (ρ₀-ρ)ᵐ)`.

These are the weighted bounds of the Cauchy–Kovalevskaya theorem in the form of Nagumo, Nirenberg
and Nishida. A series that is tame for every `M` converges (`math.DoubleSeriesTameStep`).

This file contains the definition and the closure properties that do not use products of series:

* `Tame.mono`, `Tame.anti`: monotone in `B`, antitone in the cutoff `M`;
* `tame_zero`, `tame_const`, `tame_one`, `tame_natCast`, `tame_ofNat`, `tame_Y`: constants and
  `y`;
* `Tame.add`, `Tame.neg`, `Tame.sub`, `Tame.const_mul`, `Tame.ofNat_mul`: linear combinations;
* `Tame.Y_mul`, `Tame.one_sub_Y_mul`, `Tame.one_add_Y_mul`: the factors `y`, `1 - y`, `1 + y`;
* `Tame.J1`, `Tame.J2`: the two integral operators;
* `Tame.of_order_zero`, `Tame.succ`: the cutoff `0`, and the passage from `M` to `M + 1`.

A derivative in `y` of a tame series is not tame. It satisfies the weaker bound

  `nrm ρ m U ≤ B Kᵐ / ((m+1) (ρ₀-ρ)ᵐ⁺¹)`,

which is the second definition of this file, `DTame K ρ₀ B M U` (tame after the loss of one
derivative). It has the same closure properties, and a tame series is also tame after the loss
of one derivative, with the constant `ρ₀ B` (`Tame.toDTame`).

The constants are explicit and not optimal. Nothing here says that any particular series is tame
beyond the constants and `y`.
-/
namespace Theory.DoubleSeries
noncomputable section
set_option autoImplicit false

/-- `Tame K ρ₀ B M U`: for every order `m ≤ M` in `t` and every radius `0 < ρ < ρ₀`,
`nrm ρ m U ≤ B · tameWeight K (ρ₀ - ρ) m = B Kᵐ / ((m+1)² (ρ₀-ρ)ᵐ)` (see `tameWeight_eq`).
The number `M` is a cutoff. The sign conditions on `K`, `ρ₀` and `B` are part of the definition
so that the closure lemmas need no side conditions. -/
structure Tame (K ρ₀ B : ℝ) (M : ℕ) (U : Formal) : Prop where
  K_pos : 0 < K
  ρ₀_pos : 0 < ρ₀
  B_nonneg : 0 ≤ B
  bound : ∀ m ≤ M, ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
    nrm ρ m U ≤ ENNReal.ofReal (B * tameWeight K (ρ₀ - ρ) m)

namespace Tame
variable {K ρ₀ B B₁ B₂ : ℝ} {M : ℕ} {U V : Formal}

/-- A tame bound stays true for a larger constant. -/
theorem mono (h : Tame K ρ₀ B₁ M U) (hB : B₁ ≤ B₂) : Tame K ρ₀ B₂ M U where
  K_pos := h.K_pos
  ρ₀_pos := h.ρ₀_pos
  B_nonneg := h.B_nonneg.trans hB
  bound m hm ρ hρ hρ' := (h.bound m hm ρ hρ hρ').trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hB (tameWeight_nonneg h.K_pos.le (sub_pos.mpr hρ') m)))

/-- A tame bound stays true for a smaller cutoff. -/
theorem anti {M' : ℕ} (h : Tame K ρ₀ B M U) (hM : M' ≤ M) : Tame K ρ₀ B M' U where
  K_pos := h.K_pos
  ρ₀_pos := h.ρ₀_pos
  B_nonneg := h.B_nonneg
  bound m hm ρ hρ hρ' := h.bound m (hm.trans hM) ρ hρ hρ'

/-- A tame bound up to order `M` only concerns the coefficients of `tᵐ` with `m ≤ M`. -/
theorem congr_coeff (h : Tame K ρ₀ B M U)
    (hUV : ∀ m ≤ M, PowerSeries.coeff m V = PowerSeries.coeff m U) : Tame K ρ₀ B M V where
  K_pos := h.K_pos
  ρ₀_pos := h.ρ₀_pos
  B_nonneg := h.B_nonneg
  bound m hm ρ hρ hρ' := by
    rw [nrm_congr (hUV m hm) ρ]
    exact h.bound m hm ρ hρ hρ'

/-- If the norms of `V` are at most `c` times those of `U`, then `V` is tame with `c B`. -/
theorem of_nrm_le {c : ℝ} (h : Tame K ρ₀ B M U) (hc : 0 ≤ c)
    (hV : ∀ m ≤ M, ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → nrm ρ m V ≤ ENNReal.ofReal c * nrm ρ m U) :
    Tame K ρ₀ (c * B) M V where
  K_pos := h.K_pos
  ρ₀_pos := h.ρ₀_pos
  B_nonneg := mul_nonneg hc h.B_nonneg
  bound m hm ρ hρ hρ' := by
    refine (hV m hm ρ hρ hρ').trans ?_
    rw [mul_assoc, ENNReal.ofReal_mul hc]
    exact mul_le_mul' le_rfl (h.bound m hm ρ hρ hρ')

/-- The sum of two tame series is tame, with the sum of the constants. -/
theorem add (h₁ : Tame K ρ₀ B₁ M U) (h₂ : Tame K ρ₀ B₂ M V) :
    Tame K ρ₀ (B₁ + B₂) M (U + V) where
  K_pos := h₁.K_pos
  ρ₀_pos := h₁.ρ₀_pos
  B_nonneg := add_nonneg h₁.B_nonneg h₂.B_nonneg
  bound m hm ρ hρ hρ' := by
    have hw := tameWeight_nonneg h₁.K_pos.le (sub_pos.mpr hρ') m
    rw [add_mul, ENNReal.ofReal_add (mul_nonneg h₁.B_nonneg hw) (mul_nonneg h₂.B_nonneg hw)]
    exact (nrm_add_le hρ.le m U V).trans
      (add_le_add (h₁.bound m hm ρ hρ hρ') (h₂.bound m hm ρ hρ hρ'))

/-- The negative of a tame series is tame, with the same constant. -/
theorem neg (h : Tame K ρ₀ B M U) : Tame K ρ₀ B M (-U) where
  K_pos := h.K_pos
  ρ₀_pos := h.ρ₀_pos
  B_nonneg := h.B_nonneg
  bound m hm ρ hρ hρ' := by
    rw [nrm_neg]
    exact h.bound m hm ρ hρ hρ'

/-- The difference of two tame series is tame, with the sum of the constants. -/
theorem sub (h₁ : Tame K ρ₀ B₁ M U) (h₂ : Tame K ρ₀ B₂ M V) :
    Tame K ρ₀ (B₁ + B₂) M (U - V) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

/-- A constant multiple of a tame series. -/
theorem const_mul (h : Tame K ρ₀ B M U) (c : ℝ) : Tame K ρ₀ (|c| * B) M (const c * U) :=
  h.of_nrm_le (abs_nonneg c) fun m _ ρ _ _ => (nrm_const_mul ρ c m U).le

/-- A numeral factor, such as `8 * U`. -/
theorem ofNat_mul (h : Tame K ρ₀ B M U) (n : ℕ) [n.AtLeastTwo] :
    Tame K ρ₀ (OfNat.ofNat n * B) M ((OfNat.ofNat n : Formal) * U) := by
  have h' := h.const_mul (OfNat.ofNat n)
  rwa [Nat.abs_ofNat, const_ofNat] at h'

/-- The factor `y` costs the factor `ρ₀`. -/
theorem Y_mul (h : Tame K ρ₀ B M U) : Tame K ρ₀ (ρ₀ * B) M (Y * U) :=
  h.of_nrm_le h.ρ₀_pos.le fun m _ _ hρ hρ' =>
    (nrm_Y_mul hρ.le m U).le.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hρ'.le) le_rfl)

/-- The factor `1 - y` costs the factor `1 + ρ₀`. -/
theorem one_sub_Y_mul (h : Tame K ρ₀ B M U) : Tame K ρ₀ ((1 + ρ₀) * B) M ((1 - Y) * U) := by
  have e : (1 - Y) * U = U - Y * U := by ring
  have e' : (1 + ρ₀) * B = B + ρ₀ * B := by ring
  rw [e, e']
  exact h.sub h.Y_mul

/-- The factor `1 + y` costs the factor `1 + ρ₀`. -/
theorem one_add_Y_mul (h : Tame K ρ₀ B M U) : Tame K ρ₀ ((1 + ρ₀) * B) M ((1 + Y) * U) := by
  have e : (1 + Y) * U = U + Y * U := by ring
  have e' : (1 + ρ₀) * B = B + ρ₀ * B := by ring
  rw [e, e']
  exact h.add h.Y_mul

/-- The primitive in `y` costs the factor `ρ₀`. -/
theorem J1 (h : Tame K ρ₀ B M U) : Tame K ρ₀ (ρ₀ * B) M (J1 U) :=
  h.of_nrm_le h.ρ₀_pos.le fun m _ _ hρ hρ' =>
    (nrm_J1_le hρ.le m U).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hρ'.le) le_rfl)

/-- The operator `J2` halves the constant. -/
theorem J2 (h : Tame K ρ₀ B M U) : Tame K ρ₀ (B / 2) M (J2 U) := by
  have h' := h.of_nrm_le (c := 1 / 2) (by norm_num) fun m _ _ hρ _ => nrm_J2_le hρ.le m U
  have e : 1 / 2 * B = B / 2 := by ring
  rwa [e] at h'

/-- At the cutoff `0` a tame bound is a bound for the coefficient of `t⁰` alone. -/
theorem of_order_zero (hK : 0 < K) (hρ₀ : 0 < ρ₀) (hB : 0 ≤ B)
    (h : ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → nrm ρ 0 U ≤ ENNReal.ofReal B) : Tame K ρ₀ B 0 U where
  K_pos := hK
  ρ₀_pos := hρ₀
  B_nonneg := hB
  bound m hm ρ hρ hρ' := by
    obtain rfl : m = 0 := Nat.le_zero.mp hm
    rw [tameWeight_zero, mul_one]
    exact h ρ hρ hρ'

/-- From the cutoff `M` to `M + 1`: it is enough to add the bound at order `M + 1`. -/
theorem succ (h : Tame K ρ₀ B M U)
    (hM : ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
      nrm ρ (M + 1) U ≤ ENNReal.ofReal (B * tameWeight K (ρ₀ - ρ) (M + 1))) :
    Tame K ρ₀ B (M + 1) U where
  K_pos := h.K_pos
  ρ₀_pos := h.ρ₀_pos
  B_nonneg := h.B_nonneg
  bound m hm ρ hρ hρ' := by
    rcases hm.lt_or_eq with hlt | rfl
    · exact h.bound m (Nat.lt_succ_iff.mp hlt) ρ hρ hρ'
    · exact hM ρ hρ hρ'

end Tame

/-! ## Constants and `y` -/

section
variable {K ρ₀ : ℝ}

/-- The zero series is tame with `B = 0`. -/
theorem tame_zero (hK : 0 < K) (hρ₀ : 0 < ρ₀) (M : ℕ) : Tame K ρ₀ 0 M 0 where
  K_pos := hK
  ρ₀_pos := hρ₀
  B_nonneg := le_rfl
  bound m _ ρ _ _ := by
    rw [nrm_zero]
    exact zero_le

/-- A constant `c` is tame with `B = |c|`. -/
theorem tame_const (hK : 0 < K) (hρ₀ : 0 < ρ₀) (c : ℝ) (M : ℕ) :
    Tame K ρ₀ |c| M (const c) where
  K_pos := hK
  ρ₀_pos := hρ₀
  B_nonneg := abs_nonneg c
  bound m _ ρ _ _ := by
    rw [nrm_const]
    split_ifs with hm
    · subst hm
      exact le_of_eq (by rw [tameWeight_zero, mul_one])
    · exact zero_le

/-- The series `1` is tame with `B = 1`. -/
theorem tame_one (hK : 0 < K) (hρ₀ : 0 < ρ₀) (M : ℕ) : Tame K ρ₀ 1 M 1 := by
  have h := tame_const hK hρ₀ 1 M
  rwa [abs_one, const_one] at h

/-- A natural number `n`, as a series, is tame with `B = n`. -/
theorem tame_natCast (hK : 0 < K) (hρ₀ : 0 < ρ₀) (n M : ℕ) : Tame K ρ₀ n M (n : Formal) := by
  have h := tame_const hK hρ₀ (n : ℝ) M
  rwa [Nat.abs_cast, const_natCast] at h

/-- A numeral, as a series, is tame with the same numeral as the constant. -/
theorem tame_ofNat (hK : 0 < K) (hρ₀ : 0 < ρ₀) (n : ℕ) [n.AtLeastTwo] (M : ℕ) :
    Tame K ρ₀ (OfNat.ofNat n) M (OfNat.ofNat n : Formal) := by
  have h := tame_const hK hρ₀ (OfNat.ofNat n) M
  rwa [Nat.abs_ofNat, const_ofNat] at h

/-- The series `y` is tame with `B = ρ₀`. -/
theorem tame_Y (hK : 0 < K) (hρ₀ : 0 < ρ₀) (M : ℕ) : Tame K ρ₀ ρ₀ M Y := by
  have h := (tame_one hK hρ₀ M).Y_mul
  rwa [mul_one, mul_one] at h

end

/-! ## Tame after the loss of one derivative -/

/-- `DTame K ρ₀ B M U`: for every order `m ≤ M` in `t` and every radius `0 < ρ < ρ₀`,
`nrm ρ m U ≤ B · lossWeight K (ρ₀ - ρ) m = B Kᵐ / ((m+1) (ρ₀-ρ)ᵐ⁺¹)` (see `lossWeight_eq`).
This is the bound satisfied by the derivative in `y` of a tame series. The sign conditions are
part of the definition, as for `Tame`. -/
structure DTame (K ρ₀ B : ℝ) (M : ℕ) (U : Formal) : Prop where
  K_pos : 0 < K
  ρ₀_pos : 0 < ρ₀
  B_nonneg : 0 ≤ B
  bound : ∀ m ≤ M, ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
    nrm ρ m U ≤ ENNReal.ofReal (B * lossWeight K (ρ₀ - ρ) m)

namespace DTame
variable {K ρ₀ B B₁ B₂ : ℝ} {M : ℕ} {U V : Formal}

/-! The closure properties of `DTame` are those of `Tame`, with the same constants. -/

theorem mono (h : DTame K ρ₀ B₁ M U) (hB : B₁ ≤ B₂) : DTame K ρ₀ B₂ M U where
  K_pos := h.K_pos
  ρ₀_pos := h.ρ₀_pos
  B_nonneg := h.B_nonneg.trans hB
  bound m hm ρ hρ hρ' := (h.bound m hm ρ hρ hρ').trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hB (lossWeight_nonneg h.K_pos.le (sub_pos.mpr hρ') m)))

theorem anti {M' : ℕ} (h : DTame K ρ₀ B M U) (hM : M' ≤ M) : DTame K ρ₀ B M' U where
  K_pos := h.K_pos
  ρ₀_pos := h.ρ₀_pos
  B_nonneg := h.B_nonneg
  bound m hm ρ hρ hρ' := h.bound m (hm.trans hM) ρ hρ hρ'

theorem congr_coeff (h : DTame K ρ₀ B M U)
    (hUV : ∀ m ≤ M, PowerSeries.coeff m V = PowerSeries.coeff m U) : DTame K ρ₀ B M V where
  K_pos := h.K_pos
  ρ₀_pos := h.ρ₀_pos
  B_nonneg := h.B_nonneg
  bound m hm ρ hρ hρ' := by
    rw [nrm_congr (hUV m hm) ρ]
    exact h.bound m hm ρ hρ hρ'

theorem of_nrm_le {c : ℝ} (h : DTame K ρ₀ B M U) (hc : 0 ≤ c)
    (hV : ∀ m ≤ M, ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → nrm ρ m V ≤ ENNReal.ofReal c * nrm ρ m U) :
    DTame K ρ₀ (c * B) M V where
  K_pos := h.K_pos
  ρ₀_pos := h.ρ₀_pos
  B_nonneg := mul_nonneg hc h.B_nonneg
  bound m hm ρ hρ hρ' := by
    refine (hV m hm ρ hρ hρ').trans ?_
    rw [mul_assoc, ENNReal.ofReal_mul hc]
    exact mul_le_mul' le_rfl (h.bound m hm ρ hρ hρ')

theorem add (h₁ : DTame K ρ₀ B₁ M U) (h₂ : DTame K ρ₀ B₂ M V) :
    DTame K ρ₀ (B₁ + B₂) M (U + V) where
  K_pos := h₁.K_pos
  ρ₀_pos := h₁.ρ₀_pos
  B_nonneg := add_nonneg h₁.B_nonneg h₂.B_nonneg
  bound m hm ρ hρ hρ' := by
    have hw := lossWeight_nonneg h₁.K_pos.le (sub_pos.mpr hρ') m
    rw [add_mul, ENNReal.ofReal_add (mul_nonneg h₁.B_nonneg hw) (mul_nonneg h₂.B_nonneg hw)]
    exact (nrm_add_le hρ.le m U V).trans
      (add_le_add (h₁.bound m hm ρ hρ hρ') (h₂.bound m hm ρ hρ hρ'))

theorem neg (h : DTame K ρ₀ B M U) : DTame K ρ₀ B M (-U) where
  K_pos := h.K_pos
  ρ₀_pos := h.ρ₀_pos
  B_nonneg := h.B_nonneg
  bound m hm ρ hρ hρ' := by
    rw [nrm_neg]
    exact h.bound m hm ρ hρ hρ'

theorem sub (h₁ : DTame K ρ₀ B₁ M U) (h₂ : DTame K ρ₀ B₂ M V) :
    DTame K ρ₀ (B₁ + B₂) M (U - V) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

theorem const_mul (h : DTame K ρ₀ B M U) (c : ℝ) : DTame K ρ₀ (|c| * B) M (const c * U) :=
  h.of_nrm_le (abs_nonneg c) fun m _ ρ _ _ => (nrm_const_mul ρ c m U).le

theorem ofNat_mul (h : DTame K ρ₀ B M U) (n : ℕ) [n.AtLeastTwo] :
    DTame K ρ₀ (OfNat.ofNat n * B) M ((OfNat.ofNat n : Formal) * U) := by
  have h' := h.const_mul (OfNat.ofNat n)
  rwa [Nat.abs_ofNat, const_ofNat] at h'

theorem Y_mul (h : DTame K ρ₀ B M U) : DTame K ρ₀ (ρ₀ * B) M (Y * U) :=
  h.of_nrm_le h.ρ₀_pos.le fun m _ _ hρ hρ' =>
    (nrm_Y_mul hρ.le m U).le.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hρ'.le) le_rfl)

theorem one_sub_Y_mul (h : DTame K ρ₀ B M U) :
    DTame K ρ₀ ((1 + ρ₀) * B) M ((1 - Y) * U) := by
  have e : (1 - Y) * U = U - Y * U := by ring
  have e' : (1 + ρ₀) * B = B + ρ₀ * B := by ring
  rw [e, e']
  exact h.sub h.Y_mul

theorem one_add_Y_mul (h : DTame K ρ₀ B M U) :
    DTame K ρ₀ ((1 + ρ₀) * B) M ((1 + Y) * U) := by
  have e : (1 + Y) * U = U + Y * U := by ring
  have e' : (1 + ρ₀) * B = B + ρ₀ * B := by ring
  rw [e, e']
  exact h.add h.Y_mul

theorem J1 (h : DTame K ρ₀ B M U) : DTame K ρ₀ (ρ₀ * B) M (J1 U) :=
  h.of_nrm_le h.ρ₀_pos.le fun m _ _ hρ hρ' =>
    (nrm_J1_le hρ.le m U).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hρ'.le) le_rfl)

theorem J2 (h : DTame K ρ₀ B M U) : DTame K ρ₀ (B / 2) M (J2 U) := by
  have h' := h.of_nrm_le (c := 1 / 2) (by norm_num) fun m _ _ hρ _ => nrm_J2_le hρ.le m U
  have e : 1 / 2 * B = B / 2 := by ring
  rwa [e] at h'

end DTame

/-- The zero series is tame after the loss of one derivative, with `B = 0`. -/
theorem dTame_zero {K ρ₀ : ℝ} (hK : 0 < K) (hρ₀ : 0 < ρ₀) (M : ℕ) : DTame K ρ₀ 0 M 0 where
  K_pos := hK
  ρ₀_pos := hρ₀
  B_nonneg := le_rfl
  bound m _ ρ _ _ := by
    rw [nrm_zero]
    exact zero_le

/-- A tame series is tame after the loss of one derivative, with the constant `ρ₀ B`. -/
theorem Tame.toDTame {K ρ₀ B : ℝ} {M : ℕ} {U : Formal} (h : Tame K ρ₀ B M U) :
    DTame K ρ₀ (ρ₀ * B) M U where
  K_pos := h.K_pos
  ρ₀_pos := h.ρ₀_pos
  B_nonneg := mul_nonneg h.ρ₀_pos.le h.B_nonneg
  bound m hm ρ hρ hρ' := by
    have hd : 0 < ρ₀ - ρ := sub_pos.mpr hρ'
    have h1 := tameWeight_le_lossWeight h.K_pos.le hd (by linarith : ρ₀ - ρ ≤ ρ₀) m
    refine (h.bound m hm ρ hρ hρ').trans (ENNReal.ofReal_le_ofReal ?_)
    calc B * tameWeight K (ρ₀ - ρ) m
        ≤ B * (ρ₀ * lossWeight K (ρ₀ - ρ) m) := mul_le_mul_of_nonneg_left h1 h.B_nonneg
      _ = ρ₀ * B * lossWeight K (ρ₀ - ρ) m := by ring

end
end Theory.DoubleSeries
