import math.BMNThreeError
import math.BMNBetheCubic

/-!
# The particle expansion in the coupling shared with the string
-/
namespace Theory.PlaneWave.ThreeLoop
noncomputable section
set_option autoImplicit false

open Real
variable {J n : ℕ} {g : ℝ}

theorem lift_formula (J : ℕ) (x : ℝ) :
    liftEnergy J x = eigen x^3 * (1/8 + cos x^2*(3/4+cos x^2/2)/((J:ℝ)+1)
      + cos x^2*(5/2*cos x^2-3/4)/((J:ℝ)+1)^2) := by
  unfold liftEnergy eigen turn velocity acceleration secondTurn
  linear_combination (norm := (field_simp; ring))
    -3072*cos x^2*sin x^6/((J:ℝ)+1)^2*(sin_sq_add_cos_sq x)

theorem lift_coefficient (J n : ℕ) :
    factor J^3 * liftEnergy J (angle J n) = Bethe.thirdCoeff J n 0 := by
  rw [lift_formula,Bethe.thirdCoeff,← Comparison.factor_eigen,mul_pow]
  ring

theorem rescale (J n : ℕ) (g : ℝ) :
    forecast J n (factor J*g) = quadratic J n g + g^3*Bethe.thirdCoeff J n 0 := by
  rw [forecast,normalize,← lift_coefficient,mul_pow]
  ring

def window (J n : ℕ) := radius J n / factor J
def constant (J n : ℕ) := deviation J n * factor J^4

theorem window_pos (hJ : 2 ≤ J) (h : 2*n ≤ J) : 0 < window J n :=
  div_pos (radius_pos h) (factor_pos (by omega))

theorem certified (hJ : 2 ≤ J) (h : 2*n ≤ J) (hg : |g| ≤ window J n) :
    ∃ b, Actual J g b ∧
      |b - (quadratic J n g + g^3*Bethe.thirdCoeff J n 0)| ≤ constant J n*|g|^4 := by
  have p : 0 < factor J := factor_pos (by omega)
  have t : |factor J * g| ≤ radius J n := by
    rw [abs_mul,abs_of_pos p,mul_comm]
    exact (le_div_iff₀ p).mp hg
  obtain ⟨b,hb,e⟩ := enclosure hJ h t
  refine ⟨b,hb,?_⟩
  rw [rescale,abs_mul,abs_of_pos p,mul_pow,← mul_assoc] at e
  exact e

end
end Theory.PlaneWave.ThreeLoop
