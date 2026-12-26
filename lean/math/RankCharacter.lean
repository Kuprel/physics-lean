import math.UncutTower

/-!
# The finite-rank graded character

All series live over the integers. Their coefficients count the
actual eigenspaces of the completed oscillator models. Absence of
the charge-one oscillator removes one Euler factor.
-/
namespace Theory.MatrixOscillator.TraceBasis.Character
noncomputable section
set_option autoImplicit false
open PowerSeries Finset EnergyMultiplicities Module

abbrev Series := PowerSeries ℤ

def finite (n : ℕ) : Series := mk fun p => count n p
def free : Series := mk fun p => Nat.card (AllShell p)
def factor (k : ℕ) : Series := 1 - X ^ k
def denominator (n : ℕ) : Series := ∏ i ∈ range n, factor (i+1)

theorem matrix_coeff (n p : ℕ) [NeZero n] :
    coeff p (finite n) = finrank ℂ (level (matrixFlow n) p) := by
  rw [finite,coeff_mk,matrix_count]

theorem particle_coeff (n p : ℕ) [NeZero n] :
    coeff p (finite n) = finrank ℂ (level (particleFlow n) p) := by
  rw [finite,coeff_mk,particle_count]

theorem free_coeff (p : ℕ) : coeff p free = finrank ℂ (level tower p) := by
  rw [free,coeff_mk,uncut_dimension]

theorem stable {n p : ℕ} (h : p ≤ n) : coeff p (finite n) = coeff p free := by
  rw [free_coeff,below h,finite,coeff_mk]

theorem finite_one : finite 1 = 1 := by
  ext p
  simp [finite,count_one,coeff_one]

theorem multiply_factor (s : Series) (k d : ℕ) :
    coeff d (s * factor k) = coeff d s - if k ≤ d then coeff (d-k) s else 0 := by
  rw [factor,mul_sub,mul_one,map_sub,coeff_mul_X_pow']

theorem rank_step (n : ℕ) : finite (n+2) * factor (n+2) = finite (n+1) := by
  ext p
  rw [multiply_factor]
  by_cases h : n+2 ≤ p
  · simp only [finite,coeff_mk,ite_eq_left h]
    rw [count_split h,Nat.cast_add,add_sub_cancel_right]
  · simp only [finite,coeff_mk,ite_eq_right h,sub_zero,count_stable (lt_of_not_ge h)]

theorem product_formula (n : ℕ) :
    finite (n+1) * (∏ i ∈ range n, factor (i+2)) = 1 := by
  induction n with
  | zero => simp [finite_one]
  | succ n ih =>
    rw [prod_range_succ,mul_comm (∏ i ∈ range n, _),← mul_assoc,rank_step,ih]

theorem denominator_succ (m : ℕ) :
    denominator (m+1) = denominator m * factor (m+1) := by
  rw [denominator,denominator,prod_range_succ]

theorem constant_denominator (m : ℕ) : constantCoeff (denominator m) = 1 := by
  induction m with
  | zero => simp [denominator]
  | succ m ih => simp [denominator_succ,ih,factor]

def ordinary (m : ℕ) : Series := invOfUnit (denominator m) 1

theorem ordinary_inverse (m : ℕ) : ordinary m * denominator m = 1 :=
  invOfUnit_mul _ _ (constant_denominator m)

theorem ordinary_step (m : ℕ) : ordinary (m+1) * factor (m+1) = ordinary m := by
  have h : denominator m ≠ 0 := by
    intro e
    have a := ordinary_inverse m
    rw [e,mul_zero] at a
    exact zero_ne_one a
  apply mul_right_cancel₀ h
  rw [ordinary_inverse,mul_assoc,mul_comm (factor _),← denominator_succ,ordinary_inverse]

theorem ordinary_zero : ordinary 0 = 1 := by simpa [denominator] using ordinary_inverse 0

theorem remove_first (n : ℕ) : ordinary (n+1) * factor 1 = finite (n+1) := by
  induction n with
  | zero => rw [finite_one,ordinary_step,ordinary_zero]
  | succ n ih =>
    have ne : factor (n+2) ≠ 0 := by
      intro h
      have := congrArg constantCoeff h
      simp [factor] at this
    apply mul_right_cancel₀ ne
    rw [rank_step,mul_right_comm,ordinary_step,ih]

end
end Theory.MatrixOscillator.TraceBasis.Character
