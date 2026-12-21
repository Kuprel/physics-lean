import math.MassSigns
import math.LaplaceMeasure

/-!
# An isolation criterion using three unweighted observations

For readings u and fixed 0 < b < a < 1 form u(n+1) − b u(n).
It must be positive and the next such difference at least a times
as large. The two factors are exponentials of the two edges.
-/
namespace Theory.MassLaplace
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open Real LaplaceTests

def three (a b : ℝ) (u : ℕ → ℝ) (n : ℕ) :=
  0 < margin b u n ∧ a * margin b u n ≤ margin b u (n+1)

def observations (F : ℝ → ℝ) (n : ℕ) := F (n+1:ℝ)

variable {F : ℝ → ℝ} {μ : Measure ℝ} (r : Represents F μ)
include r

theorem regular_of_repr : regular μ := by
  intro n
  refine (r.finite (n+1:ℝ) (by positivity)).congr ?_
  filter_upwards with x
  rw [weight,zero_sub,neg_mul,neg_mul,mul_comm]

theorem value_eq (m : ℝ) (n : ℕ) :
    value μ m n = exp (m*(n+1:ℝ)) * observations F n := by
  rw [observations,r.value _ (by positivity),value,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [weight,← exp_add]
  congr 1
  ring

theorem margin_eq (m η : ℝ) (n : ℕ) :
    margin (exp (-η)) (value μ m) n =
      exp (m*(n+1+1:ℝ)) * margin (exp (-(m+η))) (observations F) n := by
  rw [margin,margin,value_eq r,value_eq r,Nat.cast_succ,mul_sub,← mul_assoc,← exp_add,
    ← mul_assoc (exp (m*((n:ℝ)+1+1))),← exp_add]
  congr 3
  ring

theorem signs_iff (m η : ℝ) (n : ℕ) :
    signs (exp (-η)) (value μ m) n ↔
      three (exp (-m)) (exp (-(m+η))) (observations F) n := by
  rw [signs,change,sub_nonneg,margin_eq r,margin_eq r,three,
    mul_pos_iff_of_pos_left (exp_pos _)]
  apply and_congr_right
  intro _
  symm
  rw [← mul_le_mul_iff_right₀ (exp_pos (m*((↑(n+1):ℝ)+1+1))),
    ← mul_assoc (exp (m*((↑(n+1):ℝ)+1+1))) (exp (-m)),← exp_add,Nat.cast_succ,
    show m*((n:ℝ)+1+1+1) + -m = m*(n+1+1:ℝ) by ring]

theorem three_iff {m η : ℝ} (s : μ (Iio m) = 0) (d : 0 < η) :
    isolated μ m η ↔
    ∃ᶠ n in atTop, three (exp (-m)) (exp (-(m+η))) (observations F) n := by
  rw [isolation_by_signs (regular_of_repr r) s d]
  exact ⟨fun k => k.mono fun _ u => (signs_iff r _ _ _).mp u,
    fun k => k.mono fun _ u => (signs_iff r _ _ _).mpr u⟩

end
end Theory.MassLaplace
