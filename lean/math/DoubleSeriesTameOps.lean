import math.DoubleSeriesTame

/-!
# Products, derivatives and exponentials of tame series

`Tame K ρ₀ B M U` says `nrm ρ m U ≤ B Kᵐ / ((m+1)² (ρ₀-ρ)ᵐ)` for `m ≤ M` and `0 < ρ < ρ₀`, and
`DTame K ρ₀ B M U` says `nrm ρ m U ≤ B Kᵐ / ((m+1) (ρ₀-ρ)ᵐ⁺¹)`. This file proves, with explicit
constants:

* `Tame.mul`: the product of two tame series is tame, with `7 B₁ B₂`;
* `Tame.pow`, `Tame.succ_pow`: `Uᵏ` is tame with `(7 B)ᵏ`, and `Uᵏ⁺¹` with `7ᵏ Bᵏ⁺¹`;
* `Tame.dy` (Nagumo's lemma): the derivative in `y` of a tame series is tame after the loss of
  one derivative, with `3 B`;
* `Tame.mul_dTame`, `DTame.mul_tame`, `Tame.mul_dy`: a tame coefficient times a series that is
  tame after the loss of one derivative, with `3 B₁ B₂`; in particular `V · ∂_y U` with
  `9 B₁ B₂`;
* `Tame.exp`: the exponential of a tame series is tame, with `exp (7 B)`.

The factor `7` comes from `∑_{i+j=m} 1/((i+1)²(j+1)²) ≤ 7/(m+1)²` and the factor `3` from
`∑_{i+j=m} 1/((i+1)²(j+1)) ≤ 3/(m+1)` and from `(1 + 1/(m+1))^(m+1) ≤ 3`. The constants are not
optimal.
-/
namespace Theory.DoubleSeries
noncomputable section
set_option autoImplicit false

open Finset.HasAntidiagonal (antidiagonal mem_antidiagonal)

/-! ## Products -/

private theorem fst_le_of_mem {m : ℕ} {p : ℕ × ℕ} (hp : p ∈ antidiagonal m) : p.1 ≤ m := by
  have h := mem_antidiagonal.mp hp
  omega

private theorem snd_le_of_mem {m : ℕ} {p : ℕ × ℕ} (hp : p ∈ antidiagonal m) : p.2 ≤ m := by
  have h := mem_antidiagonal.mp hp
  omega

/-- The norm of a product at order `m`, when the norms of the factors at the orders `i ≤ m` are
bounded by weights `B₁ w₁ i` and `B₂ w₂ i` whose convolution is at most `κ w m`. -/
theorem nrm_mul_le_of_weights {ρ B₁ B₂ κ : ℝ} {m : ℕ} {U V : Formal} {w₁ w₂ w : ℕ → ℝ}
    (hρ : 0 ≤ ρ) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hw₁ : ∀ i, 0 ≤ w₁ i) (hw₂ : ∀ i, 0 ≤ w₂ i)
    (hU : ∀ i ≤ m, nrm ρ i U ≤ ENNReal.ofReal (B₁ * w₁ i))
    (hV : ∀ i ≤ m, nrm ρ i V ≤ ENNReal.ofReal (B₂ * w₂ i))
    (hw : ∑ p ∈ antidiagonal m, w₁ p.1 * w₂ p.2 ≤ κ * w m) :
    nrm ρ m (U * V) ≤ ENNReal.ofReal (κ * B₁ * B₂ * w m) := by
  have e : ∑ p ∈ antidiagonal m, B₁ * w₁ p.1 * (B₂ * w₂ p.2) =
      B₁ * B₂ * ∑ p ∈ antidiagonal m, w₁ p.1 * w₂ p.2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  calc nrm ρ m (U * V)
      ≤ ∑ p ∈ antidiagonal m, nrm ρ p.1 U * nrm ρ p.2 V := nrm_mul_le hρ m U V
    _ ≤ ∑ p ∈ antidiagonal m, ENNReal.ofReal (B₁ * w₁ p.1) * ENNReal.ofReal (B₂ * w₂ p.2) :=
        Finset.sum_le_sum fun p hp =>
          mul_le_mul' (hU p.1 (fst_le_of_mem hp)) (hV p.2 (snd_le_of_mem hp))
    _ = ∑ p ∈ antidiagonal m, ENNReal.ofReal (B₁ * w₁ p.1 * (B₂ * w₂ p.2)) :=
        Finset.sum_congr rfl fun p _ => (ENNReal.ofReal_mul (mul_nonneg hB₁ (hw₁ p.1))).symm
    _ = ENNReal.ofReal (∑ p ∈ antidiagonal m, B₁ * w₁ p.1 * (B₂ * w₂ p.2)) :=
        (ENNReal.ofReal_sum_of_nonneg fun p _ =>
          mul_nonneg (mul_nonneg hB₁ (hw₁ p.1)) (mul_nonneg hB₂ (hw₂ p.2))).symm
    _ ≤ ENNReal.ofReal (κ * B₁ * B₂ * w m) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [e]
        calc B₁ * B₂ * ∑ p ∈ antidiagonal m, w₁ p.1 * w₂ p.2
            ≤ B₁ * B₂ * (κ * w m) := mul_le_mul_of_nonneg_left hw (mul_nonneg hB₁ hB₂)
          _ = κ * B₁ * B₂ * w m := by ring

section
variable {K ρ₀ B B₁ B₂ : ℝ} {M : ℕ} {U V : Formal}

/-- The product of two tame series is tame, with the constant `7 B₁ B₂`. -/
theorem Tame.mul (h₁ : Tame K ρ₀ B₁ M U) (h₂ : Tame K ρ₀ B₂ M V) :
    Tame K ρ₀ (7 * B₁ * B₂) M (U * V) where
  K_pos := h₁.K_pos
  ρ₀_pos := h₁.ρ₀_pos
  B_nonneg := mul_nonneg (mul_nonneg (by norm_num) h₁.B_nonneg) h₂.B_nonneg
  bound m hm ρ hρ hρ' := by
    have hd : 0 < ρ₀ - ρ := sub_pos.mpr hρ'
    exact nrm_mul_le_of_weights (w₁ := tameWeight K (ρ₀ - ρ)) (w₂ := tameWeight K (ρ₀ - ρ))
      (w := tameWeight K (ρ₀ - ρ)) (κ := 7) hρ.le h₁.B_nonneg h₂.B_nonneg
      (tameWeight_nonneg h₁.K_pos.le hd) (tameWeight_nonneg h₁.K_pos.le hd)
      (fun i hi => h₁.bound i (hi.trans hm) ρ hρ hρ')
      (fun i hi => h₂.bound i (hi.trans hm) ρ hρ hρ')
      (sum_tameWeight_mul_tameWeight_le h₁.K_pos.le hd m)

/-- A tame series times a series that is tame after the loss of one derivative is tame after
the loss of one derivative, with the constant `3 B₁ B₂`. -/
theorem Tame.mul_dTame (h₁ : Tame K ρ₀ B₁ M U) (h₂ : DTame K ρ₀ B₂ M V) :
    DTame K ρ₀ (3 * B₁ * B₂) M (U * V) where
  K_pos := h₁.K_pos
  ρ₀_pos := h₁.ρ₀_pos
  B_nonneg := mul_nonneg (mul_nonneg (by norm_num) h₁.B_nonneg) h₂.B_nonneg
  bound m hm ρ hρ hρ' := by
    have hd : 0 < ρ₀ - ρ := sub_pos.mpr hρ'
    exact nrm_mul_le_of_weights (w₁ := tameWeight K (ρ₀ - ρ)) (w₂ := lossWeight K (ρ₀ - ρ))
      (w := lossWeight K (ρ₀ - ρ)) (κ := 3) hρ.le h₁.B_nonneg h₂.B_nonneg
      (tameWeight_nonneg h₁.K_pos.le hd) (lossWeight_nonneg h₁.K_pos.le hd)
      (fun i hi => h₁.bound i (hi.trans hm) ρ hρ hρ')
      (fun i hi => h₂.bound i (hi.trans hm) ρ hρ hρ')
      (sum_tameWeight_mul_lossWeight_le h₁.K_pos.le hd m)

/-- The same with the factors in the other order. -/
theorem DTame.mul_tame (h₁ : DTame K ρ₀ B₁ M U) (h₂ : Tame K ρ₀ B₂ M V) :
    DTame K ρ₀ (3 * B₁ * B₂) M (U * V) := by
  have h := h₂.mul_dTame h₁
  have e : 3 * B₂ * B₁ = 3 * B₁ * B₂ := by ring
  rwa [e, mul_comm V U] at h

/-- Powers of a tame series: `Uᵏ` is tame with the constant `(7 B)ᵏ`. -/
theorem Tame.pow (h : Tame K ρ₀ B M U) (k : ℕ) : Tame K ρ₀ ((7 * B) ^ k) M (U ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact tame_one h.K_pos h.ρ₀_pos M
  | succ k ih =>
    have e : (7 * B) ^ (k + 1) = 7 * (7 * B) ^ k * B := by ring
    rw [pow_succ U k, e]
    exact ih.mul h

/-- Powers with the sharper constant: `Uᵏ⁺¹` is tame with `7ᵏ Bᵏ⁺¹`. -/
theorem Tame.succ_pow (h : Tame K ρ₀ B M U) (k : ℕ) :
    Tame K ρ₀ (7 ^ k * B ^ (k + 1)) M (U ^ (k + 1)) := by
  induction k with
  | zero =>
    have e : (7 : ℝ) ^ 0 * B ^ (0 + 1) = B := by ring
    have e' : U ^ (0 + 1) = U := by ring
    rw [e, e']
    exact h
  | succ k ih =>
    have e : (7 : ℝ) ^ (k + 1) * B ^ (k + 1 + 1) = 7 * (7 ^ k * B ^ (k + 1)) * B := by ring
    rw [pow_succ U (k + 1), e]
    exact ih.mul h

/-! ## The derivative in `y` -/

/-- Nagumo's lemma for tame series. The derivative in `y` of a tame series is tame after the
loss of one derivative, with the constant `3 B`. The proof uses `nrm_dy_le` with the step
`(ρ₀ - ρ)/(m + 2)` at order `m`. -/
theorem Tame.dy (h : Tame K ρ₀ B M U) : DTame K ρ₀ (3 * B) M (dy U) where
  K_pos := h.K_pos
  ρ₀_pos := h.ρ₀_pos
  B_nonneg := mul_nonneg (by norm_num) h.B_nonneg
  bound m hm ρ hρ hρ' := by
    have hd : 0 < ρ₀ - ρ := sub_pos.mpr hρ'
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (ρ₀ - ρ) / ((m : ℝ) + 1 + 1) := ⟨_, rfl⟩
    have hη0 : 0 < η := by
      rw [hη]
      exact div_pos hd (by linarith)
    have hηlt : η < ρ₀ - ρ := by
      rw [hη]
      exact div_lt_self hd (by linarith)
    have hw := tameWeight_div_le_lossWeight h.K_pos.le hd m hη
    have e : ρ₀ - (ρ + η) = ρ₀ - ρ - η := by ring
    have h1 := h.bound m hm (ρ + η) (by linarith) (by linarith)
    rw [e] at h1
    refine (nrm_dy_le hρ.le hη0 m U).trans ?_
    calc ENNReal.ofReal η⁻¹ * nrm (ρ + η) m U
        ≤ ENNReal.ofReal η⁻¹ * ENNReal.ofReal (B * tameWeight K (ρ₀ - ρ - η) m) :=
          mul_le_mul' le_rfl h1
      _ = ENNReal.ofReal (η⁻¹ * (B * tameWeight K (ρ₀ - ρ - η) m)) :=
          (ENNReal.ofReal_mul (inv_nonneg.mpr hη0.le)).symm
      _ ≤ ENNReal.ofReal (3 * B * lossWeight K (ρ₀ - ρ) m) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc η⁻¹ * (B * tameWeight K (ρ₀ - ρ - η) m)
              = B * (tameWeight K (ρ₀ - ρ - η) m / η) := by ring
            _ ≤ B * (3 * lossWeight K (ρ₀ - ρ) m) := mul_le_mul_of_nonneg_left hw h.B_nonneg
            _ = 3 * B * lossWeight K (ρ₀ - ρ) m := by ring

/-- A tame coefficient times the derivative in `y` of a tame series is tame after the loss of
one derivative, with the constant `9 B₁ B₂`. -/
theorem Tame.mul_dy (h₁ : Tame K ρ₀ B₁ M V) (h₂ : Tame K ρ₀ B₂ M U) :
    DTame K ρ₀ (9 * B₁ * B₂) M (V * DoubleSeries.dy U) := by
  have h := h₁.mul_dTame h₂.dy
  have e : 3 * B₁ * (3 * B₂) = 9 * B₁ * B₂ := by ring
  rwa [e] at h

/-! ## The exponential -/

/-- The exponential of a tame series is tame, with the constant `exp (7 B)`. The constant stays
bounded as `B → 0`. -/
theorem Tame.exp (h : Tame K ρ₀ B M U) : Tame K ρ₀ (Real.exp (7 * B)) M (exp U) where
  K_pos := h.K_pos
  ρ₀_pos := h.ρ₀_pos
  B_nonneg := (Real.exp_pos _).le
  bound m hm ρ hρ hρ' := by
    have hw := tameWeight_nonneg h.K_pos.le (sub_pos.mpr hρ') m
    have hB7 : 0 ≤ 7 * B := mul_nonneg (by norm_num) h.B_nonneg
    have h1 : ∀ k : ℕ, ENNReal.ofReal ((k.factorial : ℝ)⁻¹) * nrm ρ m (U ^ k) ≤
        ENNReal.ofReal ((7 * B) ^ k / (k.factorial : ℝ) * tameWeight K (ρ₀ - ρ) m) := by
      intro k
      have hk : (0 : ℝ) ≤ (k.factorial : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
      have e : (k.factorial : ℝ)⁻¹ * ((7 * B) ^ k * tameWeight K (ρ₀ - ρ) m) =
          (7 * B) ^ k / (k.factorial : ℝ) * tameWeight K (ρ₀ - ρ) m := by ring
      calc ENNReal.ofReal ((k.factorial : ℝ)⁻¹) * nrm ρ m (U ^ k)
          ≤ ENNReal.ofReal ((k.factorial : ℝ)⁻¹) *
              ENNReal.ofReal ((7 * B) ^ k * tameWeight K (ρ₀ - ρ) m) :=
            mul_le_mul' le_rfl ((h.pow k).bound m hm ρ hρ hρ')
        _ = ENNReal.ofReal ((k.factorial : ℝ)⁻¹ * ((7 * B) ^ k * tameWeight K (ρ₀ - ρ) m)) :=
            (ENNReal.ofReal_mul hk).symm
        _ = ENNReal.ofReal ((7 * B) ^ k / (k.factorial : ℝ) * tameWeight K (ρ₀ - ρ) m) := by
            rw [e]
    refine (nrm_exp_le hρ.le m U).trans (ENNReal.tsum_le_of_sum_range_le fun n => ?_)
    calc ∑ k ∈ Finset.range n, ENNReal.ofReal ((k.factorial : ℝ)⁻¹) * nrm ρ m (U ^ k)
        ≤ ∑ k ∈ Finset.range n,
            ENNReal.ofReal ((7 * B) ^ k / (k.factorial : ℝ) * tameWeight K (ρ₀ - ρ) m) :=
          Finset.sum_le_sum fun k _ => h1 k
      _ = ENNReal.ofReal (∑ k ∈ Finset.range n,
            (7 * B) ^ k / (k.factorial : ℝ) * tameWeight K (ρ₀ - ρ) m) :=
          (ENNReal.ofReal_sum_of_nonneg fun k _ =>
            mul_nonneg (div_nonneg (pow_nonneg hB7 k) (Nat.cast_nonneg _)) hw).symm
      _ ≤ ENNReal.ofReal (Real.exp (7 * B) * tameWeight K (ρ₀ - ρ) m) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg hB7 n) hw

end

end
end Theory.DoubleSeries
