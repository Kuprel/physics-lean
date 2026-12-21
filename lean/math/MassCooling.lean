import math.MassThree

/-!
# An open energy window from consecutive differences

For comparison with the scalar mass readings use the same positive
integer times and the exponential of the proposed lower edge.
-/
namespace Theory.MassLaplace
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open Real LaplaceTests

def cools (a : ℝ) (u : ℕ → ℝ) (n : ℕ) :=
  u (n+1) - u (n+2) ≤ a * (u n - u (n+1))

theorem cools_iff (a : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    cools a u n ↔ 0 ≤ change a u n := by
  unfold cools change margin
  constructor <;> intro v <;> linarith only [v]

variable {F : ℝ → ℝ} {μ : Measure ℝ} {m : ℝ} (r : Represents F μ)
include r

theorem plain : value μ 0 = observations F := by
  funext n
  simp only [value_eq r,zero_mul,exp_zero,one_mul]

theorem cools_all (d : μ (Ioo 0 m) = 0) (n : ℕ) :
    cools (exp (-m)) (observations F) n := by
  rw [cools_iff,← plain r]
  exact change_nonneg (η := m) (regular_of_repr r) (supported.mpr r.support)
    (by rwa [zero_add]) n

theorem cools_window
    (k : ∃ᶠ n in atTop, cools (exp (-m)) (observations F) n) : μ (Ioo 0 m) = 0 := by
  have e := (gap_iff_change (η := m) (regular_of_repr r) (supported.mpr r.support)).mpr
  rw [zero_add,plain r] at e
  exact e (k.mono fun n u => (cools_iff _ _ n).mp u)

end
end Theory.MassLaplace
