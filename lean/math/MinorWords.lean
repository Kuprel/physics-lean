import math.MinorNorm

/-!
# Arbitrary products of traces between centered minors

A word lists the orders inserted. Normalize the incoming and outgoing
minor and each trace separately. No norm or resolution for an
intermediate state enters the definition.
-/
namespace Theory.MatrixOscillator.Minor
noncomputable section
set_option autoImplicit false
open MvPolynomial CompletedFock
open scoped InnerProductSpace

variable {N k : ℕ} {w : List ℕ}

def product (N : ℕ) (w : List ℕ) := (w.map (probe N)).prod

def factors (N : ℕ) (w : List ℕ) := (w.map (sign N)).prod

def scale (N : ℕ) (w : List ℕ) := (w.map fun q => ‖embed (probe N q)‖).prod

def reading (N k : ℕ) (w : List ℕ) : ℂ :=
  pair (product N w * column N (k-w.sum)) (column N k) /
    ((‖embed (column N (k-w.sum))‖ * ‖embed (column N k)‖ * scale N w : ℝ) : ℂ)

theorem product_center (N : ℕ) (w : List ℕ) :
    product N w = center N ((w.map (power N)).prod) := by
  induction w with
  | nil => simp [product]
  | cons q w ih =>
    rw [product,List.map_cons,List.prod_cons,← product,ih,probe,
      List.map_cons,List.prod_cons,map_mul]

theorem factors_real (N : ℕ) (w : List ℕ) :
    starRingEnd ℂ (factors N w) = factors N w := by
  simp [factors,map_list_prod,List.map_map,Function.comp_def,phase_real]

theorem repeated_insertion (h : k ≤ N) (d : w.sum ≤ k) (f : Ring N) :
    pair (column N k) (product N w * center N f) =
      factors N w * ((N-k+1).ascFactorial w.sum:ℂ) *
        pair (column N (k-w.sum)) (center N f) := by
  induction w generalizing k with
  | nil => simp [product,factors]
  | cons q w ih =>
    rw [List.sum_cons] at d
    have a : q ≤ k := by omega
    have b : w.sum ≤ k-q := by omega
    rw [product,List.map_cons,List.prod_cons,← product,mul_assoc,product_center,
      ← map_mul,emission h a,map_mul,← product_center,ih (by omega) b,
      factors,factors,List.map_cons,List.prod_cons,List.sum_cons,
      ← Nat.ascFactorial_mul_ascFactorial,Nat.cast_mul,
      show N-k+1+q = N-(k-q)+1 by omega,Nat.sub_sub]
    ring

theorem numerator (n : 0 < N) (h : k ≤ N) (d : w.sum ≤ k) :
    pair (product N w * column N (k-w.sum)) (column N k) =
      factors N w * ((N-k+1).ascFactorial w.sum:ℂ) * mass N (k-w.sum) := by
  have e := repeated_insertion h d (raw N (k-w.sum))
  rw [← column,column_pair n (by omega)] at e
  simpa only [pair,inner_conj_symm,map_mul,factors_real,map_natCast,Complex.conj_ofReal]
    using congrArg (starRingEnd ℂ) e

theorem reading_eq (n : 0 < N) (h : k ≤ N) (d : w.sum ≤ k) :
    reading N k w = factors N w / (scale N w:ℂ) *
      ((((N-k+1).ascFactorial w.sum:ℝ) * Real.sqrt (mass N (k-w.sum)) /
        Real.sqrt (mass N k) : ℝ) : ℂ) := by
  have t (j : ℕ) (b : j ≤ N) :
      Real.sqrt (mass N j) = ‖embed (column N j)‖ := by
    rw [← column_norm n b,Real.sqrt_sq (norm_nonneg _)]
  rw [reading,numerator n h d,t _ (by omega),t k h,← column_norm n (by omega : k-w.sum ≤ N)]
  push_cast
  by_cases z : (‖embed (column N (k-w.sum))‖:ℂ) = 0
  · simp [z]
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp

end
end Theory.MatrixOscillator.Minor
