import math.WilsonSliceGap

/-!
# The numbers of the recursion for the line types

Let s be the root of λ B^j. The reflection gains the part 1/(8k) of the main term, and this beats all
terms of a higher order if k⁵ s is small (`twist_number`).
-/

set_option autoImplicit false

namespace Theory.WilsonSquares
open Finset
noncomputable section

theorem twist_number {k D H T s B e : ℝ} (hk : 1 ≤ k) (D0 : 0 ≤ D) (H0 : 0 ≤ H) (s0 : 0 ≤ s)
    (B0 : 0 ≤ B) (hr : k^5*s ≤ e) (e1 : e ≤ 1) (h1 : 65536*(H*e) ≤ 1) (h2 : 16777216*(D*e) ≤ 1)
    (hT : 16*T ≤ D) :
    B*(1 - 1/(8*k))*(D*(k^8*s^2)) + 8*B*(H*(k^3*s)*(D*((2*k)^8*s^2)) + (D*((2*k)^8*s^2))^2) +
      T*(k^7*(B*s^2)) ≤ D*(k^8*(B*s^2)) := by
  have k0 : 0 < k := by linarith only [hk]
  have e0 : 0 ≤ e := (by positivity : 0 ≤ k^5*s).trans hr
  let q := k^7*(B*s^2)
  have q0 : 0 ≤ q := by positivity
  have a1 : B*(1 - 1/(8*k))*(D*(k^8*s^2)) = D*(k^8*(B*s^2)) - D*q/8 := by
    simp only [q]
    field_simp
  have b : k^4*s ≤ e := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk (by norm_num)) s0).trans hr
  have b' : k^9*s^2 ≤ e := by
    calc k^9*s^2 ≤ k^10*s^2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk (by norm_num)) (sq_nonneg s)
      _ = (k^5*s)^2 := by ring
      _ ≤ e^2 := pow_le_pow_left₀ (by positivity) hr 2
      _ ≤ e := by nlinarith only [e0,e1]
  have a2 : 8*B*(H*(k^3*s)*(D*((2*k)^8*s^2))) = 2048*(H*(k^4*s))*(D*q) := by
    simp only [q]
    ring
  have a3 : 8*B*(D*((2*k)^8*s^2))^2 = 524288*(D*(k^9*s^2))*(D*q) := by
    simp only [q]
    ring
  have dq : 0 ≤ D*q := mul_nonneg D0 q0
  have c2 : 2048*(H*(k^4*s))*(D*q) ≤ 1/32*(D*q) := by
    refine mul_le_mul_of_nonneg_right ?_ dq
    have := mul_le_mul_of_nonneg_left b H0
    linarith only [this,h1]
  have c3 : 524288*(D*(k^9*s^2))*(D*q) ≤ 1/32*(D*q) := by
    refine mul_le_mul_of_nonneg_right ?_ dq
    have := mul_le_mul_of_nonneg_left b' D0
    linarith only [this,h2]
  have c4 : T*(k^7*(B*s^2)) ≤ D*q/16 := by
    have := mul_le_mul_of_nonneg_right hT q0
    simp only [q] at this ⊢
    linarith only [this]
  rw [mul_add,a1,a2,a3]
  linarith only [c2,c3,c4]

/-- The roots of the lower levels add up to at most the root of the level j. -/
theorem root_sum {x B : ℝ} (hB : 4 ≤ B) (j : ℕ) :
    ∑ i ∈ range j, √(x*B^i) ≤ √(x*B^j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have B0 : 0 ≤ B := by linarith only [hB]
    have r : 2 ≤ √B := Real.le_sqrt_of_sq_le (by linarith only [hB])
    have e : √(x*B^(j+1)) = √B * √(x*B^j) := by
      rw [← Real.sqrt_mul B0,pow_succ]
      congr 1
      ring
    rw [sum_range_succ,e]
    have := mul_le_mul_of_nonneg_right r (Real.sqrt_nonneg (x*B^j))
    linarith only [ih,this]

/-- The bound for the difference of the two families is of a higher order. -/
theorem skew_number {κ : ℕ} {k D y ε : ℝ} (hκ : 10 ≤ κ) (hk : 1 ≤ k) (y0 : 0 ≤ y)
    (fit : k^κ*y ≤ ε) : k^5*√y ≤ √ε ∧ (0 ≤ D → D*√ε ≤ 1 → D*(k^8*y) ≤ k^3*√y) := by
  have a : k^5*√y ≤ √ε := by
    refine Real.le_sqrt_of_sq_le ?_
    calc (k^5*√y)^2 = k^10*(√y)^2 := by ring
      _ = k^10*y := by rw [Real.sq_sqrt y0]
      _ ≤ k^κ*y := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk hκ) y0
      _ ≤ ε := fit
  refine ⟨a,fun D0 h => ?_⟩
  have z : 0 ≤ k^3*√y := by positivity
  calc D*(k^8*y) = D*(k^5*√y)*(k^3*√y) := by
        have : √y*√y = y := Real.mul_self_sqrt y0
        calc D*(k^8*y) = D*(k^8*(√y*√y)) := by rw [this]
          _ = _ := by ring
    _ ≤ D*√ε*(k^3*√y) := by gcongr
    _ ≤ 1*(k^3*√y) := mul_le_mul_of_nonneg_right h z
    _ = k^3*√y := one_mul _

/-- One level lower the exponent may be multiplied by L. -/
theorem fit_down {κ i j : ℕ} {k x B ε L : ℝ} (hk : 0 ≤ k) (x0 : 0 ≤ x) (hL : L^κ ≤ B)
    (B1 : 1 ≤ B) (hi : i < j) (h : k^κ*(x*B^j) ≤ ε) : (L*k)^κ*(x*B^i) ≤ ε := by
  refine le_trans ?_ h
  have B0 : 0 ≤ B := zero_le_one.trans B1
  calc (L*k)^κ*(x*B^i) = k^κ*(x*(L^κ*B^i)) := by rw [mul_pow]; ring
    _ ≤ k^κ*(x*(B*B^i)) := by gcongr
    _ = k^κ*(x*B^(i+1)) := by rw [pow_succ]; ring
    _ ≤ k^κ*(x*B^j) := by
      have : B^(i+1) ≤ B^j := pow_le_pow_right₀ B1 hi
      gcongr

end
end Theory.WilsonSquares
