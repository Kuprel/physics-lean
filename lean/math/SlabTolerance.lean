import math.SlabDifference

/-!
# A quantitative tolerance for each difference order

The detector inequality has a fixed constant. An order-dependent
prediction accuracy absorbs the amplification of pointwise errors
under differencing.
-/
namespace Theory.SlabDifference
noncomputable section
set_option autoImplicit false

def tolerance (n : ℕ) : ℝ := (1 + 4*(2:ℝ)^(2*n))⁻¹

theorem tolerance_pos (n : ℕ) : 0 < tolerance n := by
  unfold tolerance
  positivity

theorem tolerance_lt (n : ℕ) : tolerance n < 1 := by
  unfold tolerance
  exact inv_lt_one_of_one_lt₀ (lt_add_of_pos_right _ (by positivity))

theorem allowance (n : ℕ) : 0 < 1 - tolerance n ^ 2 ∧ 1 - tolerance n ^ 2 < 1 := by
  have p := tolerance_pos n
  have h := tolerance_lt n
  constructor <;> nlinarith

theorem tolerate {n : ℕ} {f g : ℕ → ℝ} {D : ℝ}
    (d : 0 ≤ D) (h : ∀ i, |f i - g i| ≤ 4*tolerance n*D)
    (b : |diff (2*n) f 0| ≤ 24*D) : |diff (2*n) g 0| ≤ 25*D := by
  have a := uniform h (2*n)
  have c : 4*tolerance n*D*(2:ℝ)^(2*n) ≤ D := by
    rw [show 4*tolerance n*D*(2:ℝ)^(2*n) =
        (4*(2:ℝ)^(2*n)/(1+4*(2:ℝ)^(2*n)))*D by unfold tolerance; rw [div_eq_mul_inv]; ring]
    exact mul_le_of_le_one_left d ((div_le_one (by positivity)).mpr (by linarith))
  rw [abs_le] at b ⊢
  have e := abs_le.mp (a.trans c)
  constructor <;> linarith only [e.1,e.2,b.1,b.2]

end
end Theory.SlabDifference
