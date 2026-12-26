import Mathlib
import math.Irreducible

/-!
# The two weights of Nagumo's lemma and their elementary inequalities

The convergence proof for a formal solution of `∂ₜU = F(U, ∂_yU)` (the Cauchy–Kovalevskaya theorem
in the form of Nagumo, Nirenberg and Nishida) bounds the coefficient of `tᵐ`, in a weighted norm
of radius `ρ < ρ₀`, by a multiple of

* `tameWeight K d m = (K/d)ᵐ / (m+1)²`, or, after one derivative in `y` has been lost,
* `lossWeight K d m = (K/d)ᵐ / ((m+1) d)`,

where `d = ρ₀ - ρ`. This file contains only real-number inequalities about these weights. With
explicit constants it proves:

* `∑_{k<n} 1/(k+1)² ≤ 7/4` (`sum_inv_sq_le`);
* `∑_{i+j=m} 1/((i+1)²(j+1)²) ≤ 7/(m+1)²` and `∑_{i+j=m} 1/((i+1)²(j+1)) ≤ 3/(m+1)`;
* the two convolution inequalities for the weights (`sum_tameWeight_mul_tameWeight_le`,
  `sum_tameWeight_mul_lossWeight_le`), with constants `7` and `3`;
* `(1 + 1/(n+1))^(n+1) ≤ 3` and the weight inequality behind Nagumo's lemma
  (`tameWeight_div_le_lossWeight`): moving the radius by `h = d/(m+2)` and dividing by `h` turns
  a tame weight into at most `3` loss weights;
* the step in `t` (`lossWeight_div_le_tameWeight`): a loss weight of order `M`, divided by
  `M + 1`, is a tame weight of order `M + 1` up to the factor `4/K`.

Nothing here mentions power series. The constants are not optimal.
-/
namespace Theory.DoubleSeries
noncomputable section
set_option autoImplicit false

open Finset.HasAntidiagonal (antidiagonal mem_antidiagonal)

/-! ## Sums of inverse squares -/

/-- `1/(x+1)² ≤ 1/x - 1/(x+1)` for `x > 0`. -/
theorem inv_sq_le_sub {x : ℝ} (hx : 0 < x) : 1 / (x + 1) ^ 2 ≤ 1 / x - 1 / (x + 1) := by
  have hx1 : 0 < x + 1 := by linarith
  have h1 : 1 / x - 1 / (x + 1) = 1 / (x * (x + 1)) := by
    rw [div_sub_div _ _ hx.ne' hx1.ne']
    ring
  rw [h1]
  exact one_div_le_one_div_of_le (mul_pos hx hx1) (by nlinarith)

/-- From two terms on, the partial sums of `∑ 1/(k+1)²` are at most `7/4 - 1/n`. -/
theorem sum_inv_sq_le_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1) ^ 2 ≤ 7 / 4 - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Finset.sum_range_succ]
  | succ n hn ih =>
    have hx : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h := inv_sq_le_sub hx
    rw [Finset.sum_range_succ, Nat.cast_add_one]
    linarith

/-- The partial sums of `∑ 1/(k+1)²` are at most `7/4`. -/
theorem sum_inv_sq_le (n : ℕ) : ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1) ^ 2 ≤ 7 / 4 := by
  have h1 : ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1) ^ 2 ≤
      ∑ k ∈ Finset.range (n + 2), 1 / ((k : ℝ) + 1) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
      fun k _ _ => by positivity
  have h2 := sum_inv_sq_le_of_two_le (n := n + 2) (by omega)
  have h3 : (0 : ℝ) ≤ 1 / ((n + 2 : ℕ) : ℝ) := by positivity
  linarith

/-- `1/(a²b²) ≤ (2/(a+b)²) (1/a² + 1/b²)` for positive `a` and `b`. -/
theorem inv_sq_mul_inv_sq_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 / (a ^ 2 * b ^ 2) ≤ 2 / (a + b) ^ 2 * (1 / a ^ 2 + 1 / b ^ 2) := by
  have ha2 : 0 < a ^ 2 := pow_pos ha 2
  have hb2 : 0 < b ^ 2 := pow_pos hb 2
  have hS : 0 < (a + b) ^ 2 := pow_pos (add_pos ha hb) 2
  have h1 : 1 / a ^ 2 + 1 / b ^ 2 = (a ^ 2 + b ^ 2) / (a ^ 2 * b ^ 2) := by
    rw [div_add_div _ _ ha2.ne' hb2.ne']
    ring
  have h2 : 1 ≤ 2 * (a ^ 2 + b ^ 2) / (a + b) ^ 2 := by
    rw [le_div_iff₀ hS]
    nlinarith [sq_nonneg (a - b)]
  have h3 : 0 ≤ 1 / (a ^ 2 * b ^ 2) := by positivity
  calc 1 / (a ^ 2 * b ^ 2) = 1 * (1 / (a ^ 2 * b ^ 2)) := (one_mul _).symm
    _ ≤ 2 * (a ^ 2 + b ^ 2) / (a + b) ^ 2 * (1 / (a ^ 2 * b ^ 2)) :=
        mul_le_mul_of_nonneg_right h2 h3
    _ = 2 / (a + b) ^ 2 * (1 / a ^ 2 + 1 / b ^ 2) := by
        rw [h1]
        ring

/-- `1/(a²b) ≤ (1/(a+b)) (1/a² + 1/(a+b-1))` for `a, b ≥ 1`. -/
theorem inv_sq_mul_inv_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    1 / (a ^ 2 * b) ≤ 1 / (a + b) * (1 / a ^ 2 + 1 / (a + b - 1)) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hab : 0 < a + b - 1 := by linarith
  have h1 : 1 / (a * b) ≤ 1 / (a + b - 1) :=
    one_div_le_one_div_of_le hab
      (by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)])
  have h2 : 1 / (a ^ 2 * b) = 1 / (a + b) * (1 / a ^ 2 + 1 / (a * b)) := by
    rw [div_add_div _ _ (pow_pos ha0 2).ne' (mul_pos ha0 hb0).ne', div_mul_div_comm,
      div_eq_div_iff (by positivity) (by positivity)]
    ring
  have h3 : 0 ≤ 1 / (a + b) := by positivity
  rw [h2]
  exact mul_le_mul_of_nonneg_left (by linarith) h3

/-- `∑_{i+j=m} 1/((i+1)²(j+1)²) ≤ 7/(m+1)²`. -/
theorem sum_antidiagonal_inv_sq_mul_inv_sq_le (m : ℕ) :
    ∑ p ∈ antidiagonal m, 1 / (((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2) ≤
      7 / ((m : ℝ) + 1) ^ 2 := by
  have h1 : ∀ p ∈ antidiagonal m,
      1 / (((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2) ≤
        2 / ((m : ℝ) + 2) ^ 2 * (1 / ((p.1 : ℝ) + 1) ^ 2 + 1 / ((p.2 : ℝ) + 1) ^ 2) := by
    intro p hp
    have h' : (p.1 : ℝ) + (p.2 : ℝ) = (m : ℝ) := by
      exact_mod_cast mem_antidiagonal.mp hp
    have hs : (p.1 : ℝ) + 1 + ((p.2 : ℝ) + 1) = (m : ℝ) + 2 := by linarith
    have h := inv_sq_mul_inv_sq_le (a := (p.1 : ℝ) + 1) (b := (p.2 : ℝ) + 1)
      (by positivity) (by positivity)
    rwa [hs] at h
  have hA : ∑ p ∈ antidiagonal m, 1 / ((p.1 : ℝ) + 1) ^ 2 =
      ∑ k ∈ Finset.range (m + 1), 1 / ((k : ℝ) + 1) ^ 2 :=
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ => 1 / ((i : ℝ) + 1) ^ 2) m
  have hB : ∑ p ∈ antidiagonal m, 1 / ((p.2 : ℝ) + 1) ^ 2 =
      ∑ p ∈ antidiagonal m, 1 / ((p.1 : ℝ) + 1) ^ 2 :=
    Finset.Nat.sum_antidiagonal_swap (n := m) (f := fun p => 1 / ((p.1 : ℝ) + 1) ^ 2)
  have h2 : ∑ p ∈ antidiagonal m,
      (1 / ((p.1 : ℝ) + 1) ^ 2 + 1 / ((p.2 : ℝ) + 1) ^ 2) =
        2 * ∑ k ∈ Finset.range (m + 1), 1 / ((k : ℝ) + 1) ^ 2 := by
    rw [Finset.sum_add_distrib, hB, hA]
    ring
  have h3 : (0 : ℝ) ≤ 2 / ((m : ℝ) + 2) ^ 2 := by positivity
  calc ∑ p ∈ antidiagonal m, 1 / (((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2)
      ≤ ∑ p ∈ antidiagonal m,
          2 / ((m : ℝ) + 2) ^ 2 * (1 / ((p.1 : ℝ) + 1) ^ 2 + 1 / ((p.2 : ℝ) + 1) ^ 2) :=
        Finset.sum_le_sum h1
    _ = 2 / ((m : ℝ) + 2) ^ 2 * (2 * ∑ k ∈ Finset.range (m + 1), 1 / ((k : ℝ) + 1) ^ 2) := by
        rw [← Finset.mul_sum, h2]
    _ ≤ 2 / ((m : ℝ) + 2) ^ 2 * (2 * (7 / 4)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (sum_inv_sq_le (m + 1)) (by norm_num)) h3
    _ = 7 / ((m : ℝ) + 2) ^ 2 := by ring
    _ ≤ 7 / ((m : ℝ) + 1) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_left₀ (by positivity) (by linarith) 2)

/-- `∑_{i+j=m} 1/((i+1)²(j+1)) ≤ 3/(m+1)`. -/
theorem sum_antidiagonal_inv_sq_mul_inv_le (m : ℕ) :
    ∑ p ∈ antidiagonal m, 1 / (((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1)) ≤
      3 / ((m : ℝ) + 1) := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h1 : ∀ p ∈ antidiagonal m,
      1 / (((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1)) ≤
        1 / ((m : ℝ) + 2) * (1 / ((p.1 : ℝ) + 1) ^ 2 + 1 / ((m : ℝ) + 1)) := by
    intro p hp
    have h' : (p.1 : ℝ) + (p.2 : ℝ) = (m : ℝ) := by
      exact_mod_cast mem_antidiagonal.mp hp
    have hs : (p.1 : ℝ) + 1 + ((p.2 : ℝ) + 1) = (m : ℝ) + 2 := by linarith
    have e : (m : ℝ) + 2 - 1 = (m : ℝ) + 1 := by ring
    have h01 : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg p.1
    have h02 : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg p.2
    have h := inv_sq_mul_inv_le (a := (p.1 : ℝ) + 1) (b := (p.2 : ℝ) + 1)
      (by linarith) (by linarith)
    rw [hs, e] at h
    exact h
  have hA : ∑ p ∈ antidiagonal m, 1 / ((p.1 : ℝ) + 1) ^ 2 =
      ∑ k ∈ Finset.range (m + 1), 1 / ((k : ℝ) + 1) ^ 2 :=
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ => 1 / ((i : ℝ) + 1) ^ 2) m
  have h2 : ∑ p ∈ antidiagonal m,
      (1 / ((p.1 : ℝ) + 1) ^ 2 + 1 / ((m : ℝ) + 1)) =
        ∑ k ∈ Finset.range (m + 1), 1 / ((k : ℝ) + 1) ^ 2 + 1 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul,
      Nat.cast_add_one, mul_one_div_cancel hm.ne', hA]
  have h3 : (0 : ℝ) ≤ 1 / ((m : ℝ) + 2) := by positivity
  have h4 := sum_inv_sq_le (m + 1)
  calc ∑ p ∈ antidiagonal m, 1 / (((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1))
      ≤ ∑ p ∈ antidiagonal m,
          1 / ((m : ℝ) + 2) * (1 / ((p.1 : ℝ) + 1) ^ 2 + 1 / ((m : ℝ) + 1)) :=
        Finset.sum_le_sum h1
    _ = 1 / ((m : ℝ) + 2) * (∑ k ∈ Finset.range (m + 1), 1 / ((k : ℝ) + 1) ^ 2 + 1) := by
        rw [← Finset.mul_sum, h2]
    _ ≤ 1 / ((m : ℝ) + 2) * (7 / 4 + 1) := mul_le_mul_of_nonneg_left (by linarith) h3
    _ = 11 / 4 / ((m : ℝ) + 2) := by ring
    _ ≤ 3 / ((m : ℝ) + 2) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ 3 / ((m : ℝ) + 1) := div_le_div_of_nonneg_left (by norm_num) hm (by linarith)

/-! ## The exponential bound -/

/-- `(1 + 1/(n+1))^(n+1) ≤ 3`. -/
theorem one_add_inv_pow_le_three (n : ℕ) : (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1) ≤ 3 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : 1 + 1 / ((n : ℝ) + 1) ≤ Real.exp (1 / ((n : ℝ) + 1)) := by
    have h := Real.add_one_le_exp (1 / ((n : ℝ) + 1))
    linarith
  have h2 : (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1) ≤ Real.exp (1 / ((n : ℝ) + 1)) ^ (n + 1) :=
    pow_le_pow_left₀ (by positivity) h1 (n + 1)
  have h3 : Real.exp (1 / ((n : ℝ) + 1)) ^ (n + 1) = Real.exp 1 := by
    rw [← Real.exp_natCast_mul, Nat.cast_add_one, mul_one_div_cancel hn.ne']
  have h4 := Real.exp_one_lt_three
  linarith

/-- `ρ^(n+1) + (n+1) ρⁿ h ≤ (ρ+h)^(n+1)` for `ρ, h ≥ 0`: the first two terms of the binomial
formula. -/
theorem pow_succ_add_le {ρ h : ℝ} (hρ : 0 ≤ ρ) (hh : 0 ≤ h) (n : ℕ) :
    ρ ^ (n + 1) + ((n : ℝ) + 1) * ρ ^ n * h ≤ (ρ + h) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (ρ + h) * (ρ ^ (n + 1) + ((n : ℝ) + 1) * ρ ^ n * h) ≤
        (ρ + h) * (ρ + h) ^ (n + 1) :=
      mul_le_mul_of_nonneg_left ih (add_nonneg hρ hh)
    have h2 : 0 ≤ ((n : ℝ) + 1) * ρ ^ n * h * h :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hρ n)) hh) hh
    have e1 : (ρ + h) * (ρ ^ (n + 1) + ((n : ℝ) + 1) * ρ ^ n * h) =
        ρ ^ (n + 1 + 1) + ((n : ℝ) + 1 + 1) * ρ ^ (n + 1) * h +
          ((n : ℝ) + 1) * ρ ^ n * h * h := by
      ring
    have e2 : (ρ + h) * (ρ + h) ^ (n + 1) = (ρ + h) ^ (n + 1 + 1) := by ring
    rw [Nat.cast_add_one]
    linarith

/-! ## The two weights -/

/-- The weight of a tame coefficient of order `m` at distance `d` from the outer radius:
`(K/d)ᵐ / (m+1)²`. -/
def tameWeight (K d : ℝ) (m : ℕ) : ℝ := (K / d) ^ m / ((m : ℝ) + 1) ^ 2

/-- The weight after the loss of one derivative: `(K/d)ᵐ / ((m+1) d)`. -/
def lossWeight (K d : ℝ) (m : ℕ) : ℝ := (K / d) ^ m / ((m : ℝ) + 1) / d

/-- The tame weight in the usual form `Kᵐ / ((m+1)² dᵐ)`. -/
theorem tameWeight_eq (K d : ℝ) (m : ℕ) :
    tameWeight K d m = K ^ m / (((m : ℝ) + 1) ^ 2 * d ^ m) := by
  rw [tameWeight, div_pow, div_div, mul_comm (d ^ m)]

/-- The loss weight in the usual form `Kᵐ / ((m+1) d^(m+1))`. -/
theorem lossWeight_eq (K d : ℝ) (m : ℕ) :
    lossWeight K d m = K ^ m / (((m : ℝ) + 1) * d ^ (m + 1)) := by
  rw [lossWeight, div_pow, div_div, div_div]
  congr 1
  ring

theorem tameWeight_zero (K d : ℝ) : tameWeight K d 0 = 1 := by
  simp [tameWeight]

theorem tameWeight_nonneg {K d : ℝ} (hK : 0 ≤ K) (hd : 0 < d) (m : ℕ) :
    0 ≤ tameWeight K d m := by
  unfold tameWeight
  positivity

theorem lossWeight_nonneg {K d : ℝ} (hK : 0 ≤ K) (hd : 0 < d) (m : ℕ) :
    0 ≤ lossWeight K d m := by
  unfold lossWeight
  positivity

/-- The tame weight is at most `(K/d)ᵐ`. -/
theorem tameWeight_le_pow {K d : ℝ} (hK : 0 ≤ K) (hd : 0 < d) (m : ℕ) :
    tameWeight K d m ≤ (K / d) ^ m := by
  have h0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have h1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
  unfold tameWeight
  exact div_le_self (pow_nonneg (div_nonneg hK hd.le) m) h1

/-! ## Convolutions of the weights -/

/-- The tame weights are closed under convolution in `m`, up to the factor `7`. -/
theorem sum_tameWeight_mul_tameWeight_le {K d : ℝ} (hK : 0 ≤ K) (hd : 0 < d) (m : ℕ) :
    ∑ p ∈ antidiagonal m, tameWeight K d p.1 * tameWeight K d p.2 ≤
      7 * tameWeight K d m := by
  have hq : 0 ≤ (K / d) ^ m := pow_nonneg (div_nonneg hK hd.le) m
  have h1 : ∑ p ∈ antidiagonal m, tameWeight K d p.1 * tameWeight K d p.2 =
      (K / d) ^ m * ∑ p ∈ antidiagonal m,
        1 / (((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    unfold tameWeight
    rw [div_mul_div_comm, ← pow_add, mem_antidiagonal.mp hp, div_eq_mul_one_div]
  rw [h1]
  calc (K / d) ^ m * ∑ p ∈ antidiagonal m,
        1 / (((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2)
      ≤ (K / d) ^ m * (7 / ((m : ℝ) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_antidiagonal_inv_sq_mul_inv_sq_le m) hq
    _ = 7 * tameWeight K d m := by
        unfold tameWeight
        ring

private theorem frac_identity (A B x y e : ℝ) :
    A / x * (B / y / e) = A * B / e * (1 / (x * y)) := by ring

/-- A tame weight convolved with a loss weight is a loss weight, up to the factor `3`. -/
theorem sum_tameWeight_mul_lossWeight_le {K d : ℝ} (hK : 0 ≤ K) (hd : 0 < d) (m : ℕ) :
    ∑ p ∈ antidiagonal m, tameWeight K d p.1 * lossWeight K d p.2 ≤
      3 * lossWeight K d m := by
  have hq : 0 ≤ (K / d) ^ m / d := div_nonneg (pow_nonneg (div_nonneg hK hd.le) m) hd.le
  have h1 : ∑ p ∈ antidiagonal m, tameWeight K d p.1 * lossWeight K d p.2 =
      (K / d) ^ m / d * ∑ p ∈ antidiagonal m,
        1 / (((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    unfold tameWeight lossWeight
    rw [frac_identity, ← pow_add, mem_antidiagonal.mp hp]
  rw [h1]
  calc (K / d) ^ m / d * ∑ p ∈ antidiagonal m,
        1 / (((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1))
      ≤ (K / d) ^ m / d * (3 / ((m : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (sum_antidiagonal_inv_sq_mul_inv_le m) hq
    _ = 3 * lossWeight K d m := by
        unfold lossWeight
        ring

/-! ## Nagumo's lemma for the weights -/

private theorem nagumo_identity (Q R a d : ℝ) :
    Q * R / a ^ 2 * (a + 1) / d = Q / a / d * (R * ((a + 1) / a)) := by ring

/-- The weight inequality behind Nagumo's lemma. Moving the radius out by `h = d/(m+2)` and
dividing by `h` turns the tame weight of order `m` into at most three loss weights. -/
theorem tameWeight_div_le_lossWeight {K d h : ℝ} (hK : 0 ≤ K) (hd : 0 < d) (m : ℕ)
    (hh : h = d / ((m : ℝ) + 1 + 1)) :
    tameWeight K (d - h) m / h ≤ 3 * lossWeight K d m := by
  subst hh
  have ha : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have ha1 : (0 : ℝ) < (m : ℝ) + 1 + 1 := by positivity
  have e1 : d - d / ((m : ℝ) + 1 + 1) = d * ((m : ℝ) + 1) / ((m : ℝ) + 1 + 1) := by
    rw [eq_div_iff ha1.ne', sub_mul, div_mul_cancel₀ _ ha1.ne']
    ring
  have e2 : K / (d * ((m : ℝ) + 1) / ((m : ℝ) + 1 + 1)) =
      K / d * (((m : ℝ) + 1 + 1) / ((m : ℝ) + 1)) := by
    rw [div_div_eq_mul_div, div_mul_div_comm]
  have e3 : (((m : ℝ) + 1 + 1) / ((m : ℝ) + 1)) ^ (m + 1) ≤ 3 := by
    have h := one_add_inv_pow_le_three m
    have e : (1 : ℝ) + 1 / ((m : ℝ) + 1) = ((m : ℝ) + 1 + 1) / ((m : ℝ) + 1) := by
      rw [eq_div_iff ha.ne', add_mul, one_div_mul_cancel ha.ne', one_mul]
    rwa [e] at h
  have hQ : 0 ≤ (K / d) ^ m / ((m : ℝ) + 1) / d := by positivity
  unfold tameWeight lossWeight
  rw [e1, e2, mul_pow, div_div_eq_mul_div, nagumo_identity, ← pow_succ]
  calc (K / d) ^ m / ((m : ℝ) + 1) / d * (((m : ℝ) + 1 + 1) / ((m : ℝ) + 1)) ^ (m + 1)
      ≤ (K / d) ^ m / ((m : ℝ) + 1) / d * 3 := mul_le_mul_of_nonneg_left e3 hQ
    _ = 3 * ((K / d) ^ m / ((m : ℝ) + 1) / d) := mul_comm _ _

/-! ## The step in `t` -/

private theorem step_identity₁ (C Q a d : ℝ) :
    C * (Q / a / d) / a = Q / d * (C / a ^ 2) := by ring

private theorem step_identity₂ (B Q K d b : ℝ) :
    Q / d * (B * K / b ^ 2) = B * (Q * (K / d) / b ^ 2) := by ring

/-- One step in `t`. A loss bound of order `M` with constant `C`, divided by `M + 1`, is a tame
bound of order `M + 1` with constant `B`, provided `4 C ≤ B K`. -/
theorem lossWeight_div_le_tameWeight {K d B C : ℝ} (hK : 0 ≤ K) (hd : 0 < d) (hC : 0 ≤ C)
    (hBK : 4 * C ≤ B * K) (M : ℕ) :
    C * lossWeight K d M / ((M : ℝ) + 1) ≤ B * tameWeight K d (M + 1) := by
  have ha : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hQ : 0 ≤ (K / d) ^ M / d := by positivity
  have h1 : C / ((M : ℝ) + 1) ^ 2 ≤ B * K / ((M : ℝ) + 1 + 1) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : ((M : ℝ) + 1 + 1) ^ 2 ≤ 4 * ((M : ℝ) + 1) ^ 2 := by
      nlinarith [mul_nonneg ha ha]
    have h5 := mul_le_mul_of_nonneg_left h4 hC
    have h6 := mul_le_mul_of_nonneg_right hBK (sq_nonneg ((M : ℝ) + 1))
    linarith
  unfold lossWeight tameWeight
  rw [Nat.cast_add_one, pow_succ (K / d) M]
  calc C * ((K / d) ^ M / ((M : ℝ) + 1) / d) / ((M : ℝ) + 1)
      = (K / d) ^ M / d * (C / ((M : ℝ) + 1) ^ 2) := step_identity₁ _ _ _ _
    _ ≤ (K / d) ^ M / d * (B * K / ((M : ℝ) + 1 + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left h1 hQ
    _ = B * ((K / d) ^ M * (K / d) / ((M : ℝ) + 1 + 1) ^ 2) := step_identity₂ _ _ _ _ _

private theorem loss_identity₁ (Q a : ℝ) : Q / a ^ 2 = Q / a * (1 / a) := by ring

private theorem loss_identity₂ (Q a r d : ℝ) : Q / a * (r / d) = r * (Q / a / d) := by ring

/-- A tame weight is at most `ρ₀` loss weights when `d ≤ ρ₀`. -/
theorem tameWeight_le_lossWeight {K d ρ₀ : ℝ} (hK : 0 ≤ K) (hd : 0 < d) (hρ₀ : d ≤ ρ₀)
    (m : ℕ) : tameWeight K d m ≤ ρ₀ * lossWeight K d m := by
  have ha : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hQ : 0 ≤ (K / d) ^ m / ((m : ℝ) + 1) := by positivity
  have h2 : 1 / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one₀ (by linarith)]
    linarith
  have h3 : 1 ≤ ρ₀ / d := by
    rw [le_div_iff₀ hd]
    linarith
  unfold tameWeight lossWeight
  calc (K / d) ^ m / ((m : ℝ) + 1) ^ 2
      = (K / d) ^ m / ((m : ℝ) + 1) * (1 / ((m : ℝ) + 1)) := loss_identity₁ _ _
    _ ≤ (K / d) ^ m / ((m : ℝ) + 1) * (ρ₀ / d) := mul_le_mul_of_nonneg_left (h2.trans h3) hQ
    _ = ρ₀ * ((K / d) ^ m / ((m : ℝ) + 1) / d) := loss_identity₂ _ _ _ _

end
end Theory.DoubleSeries
