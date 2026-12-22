import math.DoubleSeriesTameOps
import math.DoubleSeriesTameStep
import math.DoubleSeriesTameCausal

/-!
# Checks for the weighted norm estimates on formal double series

The examples restate the results of the modules `DoubleSeriesNorm`, `DoubleSeriesNormOps`,
`DoubleSeriesTame`, `DoubleSeriesTameOps`, `DoubleSeriesTameStep` and `DoubleSeriesTameCausal`
with the weights written out: the norm, the tame bound, its closure under the operations of
the regular Einstein–scalar system, Nagumo's lemma, the exponential, the coefficient bounds with
convergence, and the induction step in the power of `t`. Two examples chain the lemmas: a
composite expression, and the model problem `∂ₜU = U ∂_yU`, whose formal solutions with tame
initial coefficient converge. The axiom reports cover the main results.
-/

set_option autoImplicit false

open Theory.DoubleSeries

/-- The norm of the coefficient of `tᵐ`: a sum of nonnegative terms in `[0, ∞]`. -/
example (ρ : ℝ) (m : ℕ) (U : Formal) :
    nrm ρ m U = ∑' n : ℕ, ENNReal.ofReal (|coeff₂ U m n| * ρ ^ n) := rfl

/-- The tame bound with the weight written out. -/
example {K ρ₀ B ρ : ℝ} {M m : ℕ} {U : Formal} (h : Tame K ρ₀ B M U) (hm : m ≤ M) (hρ : 0 < ρ)
    (hρ' : ρ < ρ₀) :
    nrm ρ m U ≤ ENNReal.ofReal (B * (K ^ m / (((m : ℝ) + 1) ^ 2 * (ρ₀ - ρ) ^ m))) := by
  rw [← tameWeight_eq K (ρ₀ - ρ) m]
  exact h.bound m hm ρ hρ hρ'

/-- Conversely, the written-out bounds and the three sign conditions are all of `Tame`. -/
example {K ρ₀ B : ℝ} {M : ℕ} {U : Formal} (hK : 0 < K) (hρ₀ : 0 < ρ₀) (hB : 0 ≤ B)
    (h : ∀ m ≤ M, ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
      nrm ρ m U ≤ ENNReal.ofReal (B * (K ^ m / (((m : ℝ) + 1) ^ 2 * (ρ₀ - ρ) ^ m)))) :
    Tame K ρ₀ B M U :=
  ⟨hK, hρ₀, hB, fun m hm ρ hρ hρ' => by
    rw [tameWeight_eq]
    exact h m hm ρ hρ hρ'⟩

/-- The bound after the loss of one derivative, with the weight written out. -/
example {K ρ₀ B ρ : ℝ} {M m : ℕ} {U : Formal} (h : DTame K ρ₀ B M U) (hm : m ≤ M) (hρ : 0 < ρ)
    (hρ' : ρ < ρ₀) :
    nrm ρ m U ≤ ENNReal.ofReal (B * (K ^ m / (((m : ℝ) + 1) * (ρ₀ - ρ) ^ (m + 1)))) := by
  rw [← lossWeight_eq K (ρ₀ - ρ) m]
  exact h.bound m hm ρ hρ hρ'

/-- Monotone in the constant, antitone in the cutoff. -/
example {K ρ₀ B B' : ℝ} {M M' : ℕ} {U : Formal} (h : Tame K ρ₀ B M U) (hB : B ≤ B')
    (hM : M' ≤ M) : Tame K ρ₀ B' M' U :=
  (h.mono hB).anti hM

/-- Zero, constants, one, a numeral and `y`. -/
example {K ρ₀ : ℝ} (hK : 0 < K) (hρ₀ : 0 < ρ₀) (c : ℝ) (M : ℕ) :
    Tame K ρ₀ 0 M 0 ∧ Tame K ρ₀ |c| M (const c) ∧ Tame K ρ₀ 1 M 1 ∧
      Tame K ρ₀ 2 M (2 : Formal) ∧ Tame K ρ₀ ρ₀ M Y :=
  ⟨tame_zero hK hρ₀ M, tame_const hK hρ₀ c M, tame_one hK hρ₀ M, tame_ofNat hK hρ₀ 2 M,
    tame_Y hK hρ₀ M⟩

/-- Linear combinations. -/
example {K ρ₀ B₁ B₂ : ℝ} {M : ℕ} {U V : Formal} (h₁ : Tame K ρ₀ B₁ M U)
    (h₂ : Tame K ρ₀ B₂ M V) (c : ℝ) :
    Tame K ρ₀ (B₁ + B₂) M (U + V) ∧ Tame K ρ₀ B₁ M (-U) ∧ Tame K ρ₀ (B₁ + B₂) M (U - V) ∧
      Tame K ρ₀ (|c| * B₁) M (const c * U) :=
  ⟨h₁.add h₂, h₁.neg, h₁.sub h₂, h₁.const_mul c⟩

/-- Numeral factors, for series that are tame and tame after the loss of one derivative. -/
example {K ρ₀ B : ℝ} {M : ℕ} {U V : Formal} (hU : Tame K ρ₀ B M U) (hV : DTame K ρ₀ B M V) :
    Tame K ρ₀ (8 * B) M (8 * U) ∧ DTame K ρ₀ (4 * B) M (4 * V) :=
  ⟨hU.ofNat_mul 8, hV.ofNat_mul 4⟩

/-- The norm of a product is a convolution in the order of `t`. -/
example {ρ : ℝ} (hρ : 0 ≤ ρ) (m : ℕ) (U V : Formal) :
    nrm ρ m (U * V) ≤
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, nrm ρ p.1 U * nrm ρ p.2 V :=
  nrm_mul_le hρ m U V

/-- The convolution inequality for the weights `(m+1)⁻²`, with the constant `7`. -/
example (m : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        1 / (((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2) ≤ 7 / ((m : ℝ) + 1) ^ 2 :=
  sum_antidiagonal_inv_sq_mul_inv_sq_le m

/-- Products and powers. -/
example {K ρ₀ B₁ B₂ : ℝ} {M : ℕ} {U V : Formal} (h₁ : Tame K ρ₀ B₁ M U)
    (h₂ : Tame K ρ₀ B₂ M V) (k : ℕ) :
    Tame K ρ₀ (7 * B₁ * B₂) M (U * V) ∧ Tame K ρ₀ ((7 * B₁) ^ k) M (U ^ k) ∧
      Tame K ρ₀ (7 ^ k * B₁ ^ (k + 1)) M (U ^ (k + 1)) :=
  ⟨h₁.mul h₂, h₁.pow k, h₁.succ_pow k⟩

/-- Multiplying by `y` multiplies the norm by the radius. -/
example {ρ : ℝ} (hρ : 0 ≤ ρ) (m : ℕ) (U : Formal) :
    nrm ρ m (Y * U) = ENNReal.ofReal ρ * nrm ρ m U :=
  nrm_Y_mul hρ m U

/-- The factors `y`, `1 - y` and `1 + y`. -/
example {K ρ₀ B : ℝ} {M : ℕ} {U : Formal} (h : Tame K ρ₀ B M U) :
    Tame K ρ₀ (ρ₀ * B) M (Y * U) ∧ Tame K ρ₀ ((1 + ρ₀) * B) M ((1 - Y) * U) ∧
      Tame K ρ₀ ((1 + ρ₀) * B) M ((1 + Y) * U) :=
  ⟨h.Y_mul, h.one_sub_Y_mul, h.one_add_Y_mul⟩

/-- The two integral operators. -/
example {ρ : ℝ} (hρ : 0 ≤ ρ) (m : ℕ) (U : Formal) :
    nrm ρ m (J1 U) ≤ ENNReal.ofReal ρ * nrm ρ m U ∧
      nrm ρ m (J2 U) ≤ ENNReal.ofReal (1 / 2) * nrm ρ m U :=
  ⟨nrm_J1_le hρ m U, nrm_J2_le hρ m U⟩

example {K ρ₀ B : ℝ} {M : ℕ} {U : Formal} (h : Tame K ρ₀ B M U) :
    Tame K ρ₀ (ρ₀ * B) M (J1 U) ∧ Tame K ρ₀ (B / 2) M (J2 U) :=
  ⟨h.J1, h.J2⟩

/-- **Nagumo's lemma.** -/
example {ρ h : ℝ} (hρ : 0 ≤ ρ) (hh : 0 < h) (m : ℕ) (U : Formal) :
    nrm ρ m (dy U) ≤ ENNReal.ofReal h⁻¹ * nrm (ρ + h) m U :=
  nrm_dy_le hρ hh m U

/-- The derivative in `y` of a tame series, with the weight written out. -/
example {K ρ₀ B ρ : ℝ} {M m : ℕ} {U : Formal} (h : Tame K ρ₀ B M U) (hm : m ≤ M) (hρ : 0 < ρ)
    (hρ' : ρ < ρ₀) :
    nrm ρ m (dy U) ≤
      ENNReal.ofReal (3 * B * (K ^ m / (((m : ℝ) + 1) * (ρ₀ - ρ) ^ (m + 1)))) := by
  rw [← lossWeight_eq K (ρ₀ - ρ) m]
  exact h.dy.bound m hm ρ hρ hρ'

/-- A tame coefficient times a derivative in `y`, with the weight written out. -/
example {K ρ₀ B₁ B₂ ρ : ℝ} {M m : ℕ} {U V : Formal} (hV : Tame K ρ₀ B₁ M V)
    (hU : Tame K ρ₀ B₂ M U) (hm : m ≤ M) (hρ : 0 < ρ) (hρ' : ρ < ρ₀) :
    nrm ρ m (V * dy U) ≤
      ENNReal.ofReal (9 * B₁ * B₂ * (K ^ m / (((m : ℝ) + 1) * (ρ₀ - ρ) ^ (m + 1)))) := by
  rw [← lossWeight_eq K (ρ₀ - ρ) m]
  exact (hV.mul_dy hU).bound m hm ρ hρ hρ'

/-- The exponential. -/
example {K ρ₀ B : ℝ} {M : ℕ} {U : Formal} (h : Tame K ρ₀ B M U) :
    Tame K ρ₀ (Real.exp (7 * B)) M (exp U) :=
  h.exp

/-- A composite expression: the constants multiply along the way. -/
example {K ρ₀ B : ℝ} {M : ℕ} {U : Formal} (h : Tame K ρ₀ B M U) :
    DTame K ρ₀ (|4| * (ρ₀ * (3 * (7 * B * B)))) M (const 4 * (Y * dy (U * U))) :=
  (h.mul h).dy.Y_mul.const_mul 4

/-- The coefficients of a tame series. -/
example {K ρ₀ B ρ : ℝ} {M m : ℕ} {U : Formal} (h : Tame K ρ₀ B M U) (hm : m ≤ M) (hρ : 0 < ρ)
    (hρ' : ρ < ρ₀) (n : ℕ) :
    |coeff₂ U m n| ≤ B * (K / (ρ₀ - ρ)) ^ m * (1 / ρ) ^ n :=
  h.coeff_le hm hρ hρ' n

/-- **Convergence** of a series that is tame for every cutoff. -/
example {K ρ₀ B ρ : ℝ} {U : Formal} (h : ∀ M, Tame K ρ₀ B M U) (hρ : 0 < ρ) (hρ' : ρ < ρ₀) :
    Converges U ((ρ₀ - ρ) / K) ρ :=
  converges_of_tame h hρ hρ'

/-- From the cutoff `M` to `M + 1`. -/
example {K ρ₀ B : ℝ} {M : ℕ} {U : Formal} (h : Tame K ρ₀ B M U)
    (hM : ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
      nrm ρ (M + 1) U ≤ ENNReal.ofReal (B * tameWeight K (ρ₀ - ρ) (M + 1))) :
    Tame K ρ₀ B (M + 1) U :=
  h.succ hM

/-- **The induction step**, with the weights written out. -/
example {K ρ₀ B c c' ρ : ℝ} {M : ℕ} {U W : Formal} (hK : 0 < K) (hc : 0 ≤ c) (hc' : 0 ≤ c')
    (hBK : B * K ≥ 4 * c * ρ₀ + 4 * c') (hρ : 0 < ρ) (hρ' : ρ < ρ₀)
    (hUW : ∀ n, coeff₂ U (M + 1) n = coeff₂ W M n / ((M : ℝ) + 1))
    (hW : nrm ρ M W ≤ ENNReal.ofReal
      (c * (K ^ M / (((M : ℝ) + 1) ^ 2 * (ρ₀ - ρ) ^ M)) +
        c' * (K ^ M / (((M : ℝ) + 1) * (ρ₀ - ρ) ^ (M + 1))))) :
    nrm ρ (M + 1) U ≤ ENNReal.ofReal
      (B * (K ^ (M + 1) / ((((M + 1 : ℕ) : ℝ) + 1) ^ 2 * (ρ₀ - ρ) ^ (M + 1)))) := by
  rw [← tameWeight_eq K (ρ₀ - ρ) M, ← lossWeight_eq K (ρ₀ - ρ) M] at hW
  rw [← tameWeight_eq K (ρ₀ - ρ) (M + 1)]
  exact nrm_succ_le hK hc hc' hBK hρ hρ' hUW hW

/-- The induction step for tame series. -/
example {K ρ₀ B C : ℝ} {M : ℕ} {U W : Formal} (hU : Tame K ρ₀ B M U) (hW : DTame K ρ₀ C M W)
    (hBK : 4 * C ≤ B * K) (hUW : ∀ n, coeff₂ U (M + 1) n = coeff₂ W M n / ((M : ℝ) + 1)) :
    Tame K ρ₀ B (M + 1) U :=
  hU.step hW hBK hUW

example {K ρ₀ B C : ℝ} {M : ℕ} {U : Formal} (hU : Tame K ρ₀ B M U)
    (hW : DTame K ρ₀ C M (dt U)) (hBK : 4 * C ≤ B * K) : Tame K ρ₀ B (M + 1) U :=
  hU.step_of_dt hW hBK

/-- **The model problem** `∂ₜU = U ∂_yU`. A formal solution whose coefficient of `t⁰` has norm at
most `B` on every radius below `ρ₀` converges on the box `|t| < (ρ₀-ρ)/K`, `|y| < ρ`, as soon as
`36 B ≤ K`. -/
example {K ρ₀ B ρ : ℝ} {U : Formal} (hK : 0 < K) (hρ₀ : 0 < ρ₀) (hB : 0 ≤ B)
    (hBK : 36 * B ≤ K) (h0 : ∀ r : ℝ, 0 < r → r < ρ₀ → nrm r 0 U ≤ ENNReal.ofReal B)
    (hU : dt U = U * dy U) (hρ : 0 < ρ) (hρ' : ρ < ρ₀) :
    Converges U ((ρ₀ - ρ) / K) ρ :=
  converges_of_tame
    (tame_of_forall_step (C := 9 * B * B) (Tame.of_order_zero hK hρ₀ hB h0)
      (by
        have h := mul_le_mul_of_nonneg_left hBK hB
        linarith)
      (fun M hM => by
        rw [hU]
        exact hM.mul_dy hM))
    hρ hρ'

/-- Causality: the coefficient of `tᵐ` of the result only involves the coefficients of `tⁱ`,
`i ≤ m`, of the arguments. -/
example {M : ℕ} {U U' V V' : Formal} (h₁ : AgreeTo M U U') (h₂ : AgreeTo M V V') :
    AgreeTo M (U * V) (U' * V') ∧ AgreeTo M (J1 U) (J1 U') ∧ AgreeTo M (J2 U) (J2 U') ∧
      AgreeTo M (dy U) (dy U') ∧ AgreeTo M (exp U) (exp U') :=
  ⟨h₁.mul h₂, h₁.J1, h₁.J2, h₁.dy, h₁.exp⟩

/-- Uniqueness of formal solutions: when `F` is causal, two solutions of `∂ₜU = F(U)` with the
same coefficient of `t⁰` are equal. -/
example {F : Formal → Formal} (hF : ∀ M U V, AgreeTo M U V → AgreeTo M (F U) (F V))
    {U V : Formal} (h0 : PowerSeries.coeff 0 U = PowerSeries.coeff 0 V) (hU : dt U = F U)
    (hV : dt V = F V) : U = V := by
  refine eq_of_forall_agreeTo fun M => ?_
  induction M with
  | zero => exact agreeTo_zero_iff.mpr h0
  | succ M ih =>
    refine AgreeTo.of_dt h0 ?_
    rw [hU, hV]
    exact hF M U V ih

/-- A tame bound up to order `M` passes to a series that agrees to order `M`. -/
example {K ρ₀ B : ℝ} {M : ℕ} {U V : Formal} (h : Tame K ρ₀ B M U) (hUV : AgreeTo M U V) :
    Tame K ρ₀ B M V :=
  h.congr_agree hUV

#print axioms sum_inv_sq_le
#print axioms sum_antidiagonal_inv_sq_mul_inv_sq_le
#print axioms sum_antidiagonal_inv_sq_mul_inv_le
#print axioms one_add_inv_pow_le_three
#print axioms pow_succ_add_le
#print axioms sum_tameWeight_mul_tameWeight_le
#print axioms sum_tameWeight_mul_lossWeight_le
#print axioms tameWeight_div_le_lossWeight
#print axioms lossWeight_div_le_tameWeight
#print axioms tameWeight_le_lossWeight
#print axioms tsum_mul_tsum_antidiagonal
#print axioms pnorm_mul_le
#print axioms nrm_add_le
#print axioms nrm_const
#print axioms nrm_const_mul
#print axioms nrm_Y_mul
#print axioms nrm_mul_le
#print axioms nrm_J1_le
#print axioms nrm_J2_le
#print axioms nrm_dy_le
#print axioms nrm_exp_le
#print axioms Tame.mono
#print axioms Tame.anti
#print axioms tame_zero
#print axioms tame_const
#print axioms tame_one
#print axioms tame_natCast
#print axioms tame_ofNat
#print axioms tame_Y
#print axioms Tame.add
#print axioms Tame.neg
#print axioms Tame.sub
#print axioms Tame.const_mul
#print axioms Tame.ofNat_mul
#print axioms Tame.Y_mul
#print axioms Tame.one_sub_Y_mul
#print axioms Tame.one_add_Y_mul
#print axioms Tame.J1
#print axioms Tame.J2
#print axioms Tame.of_order_zero
#print axioms Tame.succ
#print axioms Tame.toDTame
#print axioms DTame.mono
#print axioms DTame.add
#print axioms DTame.sub
#print axioms DTame.const_mul
#print axioms DTame.ofNat_mul
#print axioms DTame.Y_mul
#print axioms DTame.one_sub_Y_mul
#print axioms DTame.one_add_Y_mul
#print axioms DTame.J1
#print axioms DTame.J2
#print axioms nrm_mul_le_of_weights
#print axioms Tame.mul
#print axioms Tame.mul_dTame
#print axioms DTame.mul_tame
#print axioms Tame.pow
#print axioms Tame.succ_pow
#print axioms Tame.dy
#print axioms Tame.mul_dy
#print axioms Tame.exp
#print axioms Tame.coeff_le
#print axioms converges_of_tame
#print axioms nrm_succ_le
#print axioms Tame.step
#print axioms Tame.step_of_dt
#print axioms tame_of_forall_step
#print axioms agreeTo_iff_coeff₂
#print axioms agreeTo_zero_iff
#print axioms eq_of_forall_agreeTo
#print axioms AgreeTo.succ
#print axioms AgreeTo.mul
#print axioms AgreeTo.pow
#print axioms AgreeTo.J1
#print axioms AgreeTo.J2
#print axioms AgreeTo.dy
#print axioms AgreeTo.exp
#print axioms AgreeTo.dt
#print axioms AgreeTo.of_dt
#print axioms Tame.congr_agree
#print axioms DTame.congr_agree
