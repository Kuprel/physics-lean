import math.OrbitalVariance
import math.ReciprocalPowerBound

/-!
# A finite-level estimate for an averaged radial measurement

Evaluate the window at the mean squared radius. The linear error
integrates to zero and the quadratic error has a known integral.
-/
namespace Theory.Husimi
noncomputable section
set_option autoImplicit false
open MeasureTheory

def atMean (m r : ℕ) (y : ℝ) := (y^2 / (radiusMean m + y^2))^r

def offset (m r : ℕ) (y : ℝ) (z : ℂ) :=
  (shade r y z - atMean m r y) * weightAt m z +
    (r * atMean m r y / (radiusMean m + y^2)) * ((‖z‖^2-radiusMean m) * weightAt m z)

def width (m r : ℕ) (y : ℝ) :=
  ReciprocalPower.coefficient r / (radiusMean m + y^2)^2

variable {y : ℝ}

theorem offset_bounds (m r : ℕ) (hy : 0 < y) (z : ℂ) :
    0 ≤ offset m r y z ∧ offset m r y z ≤
      width m r y * ((‖z‖^2-radiusMean m)^2 * weightAt m z) := by
  let a := y^2 / (‖z‖^2+y^2)
  let b := y^2 / (radiusMean m+y^2)
  let t := (‖z‖^2-radiusMean m) / (radiusMean m+y^2)
  have p := radiusMean_pos m
  have e : b = a * (1+t) := by unfold a b t; field_simp; ring
  have a₀ : 0 ≤ a := by unfold a; positivity
  have a₁ : a ≤ 1 := (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))
  have b₀ : 0 ≤ b := by unfold b; positivity
  have b₁ : b ≤ 1 := (div_le_one (by positivity)).mpr (le_add_of_nonneg_left p.le)
  obtain ⟨l,u⟩ := ReciprocalPower.bound r a₀ a₁ b₀ b₁ e
  have d : offset m r y z = ReciprocalPower.remainder r a b t * weightAt m z := by
    unfold offset ReciprocalPower.remainder t
    change (a^r-b^r)*_ + ((r:ℝ)*b^r / _) * _ = _
    ring
  rw [d]
  refine ⟨mul_nonneg l (weightAt_nonneg m z),
    (mul_le_mul_of_nonneg_right u (weightAt_nonneg m z)).trans ?_⟩
  unfold width t
  rw [div_pow]
  exact le_of_eq (by ring)

theorem offset_integral (m r : ℕ) (hy : 0 < y) :
    Integrable (offset m r y) ∧
    (∫ z, offset m r y z) = (average m r y - atMean m r y) * massAt m := by
  have a := weighted_integrable m r hy
  have b := (weightAt_integrable m).const_mul (atMean m r y)
  have c : Integrable (fun z => (shade r y z - atMean m r y) * weightAt m z) := by
    simp only [sub_mul]
    exact a.sub b
  have d := (radial_first m).1.const_mul (r * atMean m r y / (radiusMean m + y^2))
  refine ⟨c.add d,?_⟩
  unfold offset
  rw [integral_add c d,integral_const_mul,(radial_first m).2,mul_zero,add_zero,
    sub_mul,average,div_mul_cancel₀ _ (massAt_pos _).ne']
  simp only [sub_mul]
  rw [integral_sub a b,integral_const_mul,weightAt_total]

theorem concentration (m r : ℕ) (hy : 0 < y) :
    0 ≤ average m r y - atMean m r y ∧
    average m r y - atMean m r y ≤ width m r y * radiusMean m := by
  obtain ⟨a,b⟩ := offset_integral m r hy
  have t := integral_mono a ((radial_second m).1.const_mul (width m r y))
    (fun z => (offset_bounds m r hy z).2)
  rw [b,integral_const_mul,(radial_second m).2,← mul_assoc] at t
  refine ⟨?_,le_of_mul_le_mul_right t (massAt_pos m)⟩
  apply nonneg_of_mul_nonneg_left _ (massAt_pos m)
  rw [← b]
  exact integral_nonneg (fun z => (offset_bounds _ _ hy z).1)

end
end Theory.Husimi
