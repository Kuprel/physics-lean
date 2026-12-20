import math.BMNThreeSpectrum

/-!
# A finite-coupling interval enclosing a true level of the three-loop Hamiltonian
-/
namespace Theory.PlaneWave.ThreeLoop
noncomputable section
set_option autoImplicit false

open WithLp
variable {J n : ℕ} {t : ℝ}

def radius (J n : ℕ) :=
  min 1 (magnitude (standing J (angle J n)) /
    (2*(1+magnitude (correction J (angle J n))+magnitude (secondCorrection J (angle J n)))))

def deviation (J n : ℕ) :=
  2*(magnitude (fourth J n) + magnitude (fifth J n)) / magnitude (standing J (angle J n))

theorem mag_nn (u : Line J) : 0 ≤ magnitude u := norm_nonneg _

theorem radius_pos (h : 2*n ≤ J) : 0 < radius J n := by
  apply lt_min zero_lt_one
  have := mag_nn (correction J (angle J n))
  have := mag_nn (secondCorrection J (angle J n))
  exact div_pos (magnitude_pos (standing_ne h)) (by positivity)

theorem deviation_nn (J n : ℕ) : 0 ≤ deviation J n := by
  unfold deviation magnitude
  positivity

theorem wave_bound (ht : |t| ≤ radius J n) :
    magnitude (standing J (angle J n)) ≤ 2*magnitude (wave J n t) := by
  obtain ⟨u,h⟩ := le_min_iff.mp ht
  have v := mag_nn (correction J (angle J n))
  have w := mag_nn (secondCorrection J (angle J n))
  rw [le_div_iff₀ (by positivity)] at h
  have q := mul_le_mul_of_nonneg_right (pow_le_of_le_one (abs_nonneg t) u
    (by decide : (2:ℕ) ≠ 0)) w
  have b := magnitude_bound (trial J n t) (secondCorrection J (angle J n)) (t^2)
  rw [abs_pow] at b
  change magnitude (trial J n t) ≤ magnitude (wave J n t) + _ at b
  have c := magnitude_bound (standing J (angle J n)) (correction J (angle J n)) t
  change _ ≤ magnitude (trial J n t) + _ at c
  linarith [abs_nonneg t]

theorem tail_bound (ht : |t| ≤ 1) (J n : ℕ) :
    magnitude (fourth J n + t • fifth J n) ≤ magnitude (fourth J n) + magnitude (fifth J n) := by
  have a := norm_add_le (toLp 2 (fourth J n)) (t • toLp 2 (fifth J n))
  rw [norm_smul,Real.norm_eq_abs] at a
  exact a.trans (add_le_add le_rfl (mul_le_of_le_one_left (mag_nn _) ht))

theorem enclosure (hJ : 2 ≤ J) (h : 2*n ≤ J) (ht : |t| ≤ radius J n) :
    ∃ b, Spectrum J t b ∧ |b-forecast J n t| ≤ deviation J n * |t|^4 := by
  have p := magnitude_pos (standing_ne h)
  have s := wave_bound ht
  have z : wave J n t ≠ 0 := by
    intro eq
    rw [eq,show magnitude (0 : Line J) = 0 from norm_zero] at s
    linarith
  obtain ⟨b,hb,e⟩ := certificate hJ n t z
  have r := e.trans (mul_le_mul_of_nonneg_left
    (tail_bound ((le_min_iff.mp ht).1) J n) (by positivity))
  refine ⟨b,hb,?_⟩
  rw [deviation,div_mul_eq_mul_div,le_div_iff₀ p]
  exact (mul_le_mul_of_nonneg_left s (abs_nonneg _)).trans (by linarith)

end
end Theory.PlaneWave.ThreeLoop
