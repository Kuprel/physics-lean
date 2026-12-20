import math.BMNLevels

/-!
# A certified interval containing a true energy of the truncated chain
-/
namespace Theory.PlaneWave
noncomputable section
set_option autoImplicit false

open WithLp
variable {J n : ℕ}

def width (J n : ℕ) :=
  magnitude (standing J (angle J n))/(2*(1 + magnitude (correction J (angle J n))))

def errorFactor (J n : ℕ) :=
  2*magnitude (defect J n) / magnitude (standing J (angle J n))

theorem width_pos (h : 2*n ≤ J) : 0 < width J n := by
  have a := magnitude_pos (standing_ne h)
  have b : 0 ≤ magnitude (correction J (angle J n)) := norm_nonneg _
  unfold width
  positivity

theorem errorFactor_nonneg (J n : ℕ) : 0 ≤ errorFactor J n := by
  unfold errorFactor magnitude
  positivity

theorem magnitude_bound (u v : Line J) (t : ℝ) :
    magnitude u ≤ magnitude (u + t • v) + |t| * magnitude v := by
  let a := toLp 2 u
  let b := t • toLp 2 v
  have h := norm_sub_le (a+b) b
  rw [add_sub_cancel_right] at h
  change ‖toLp 2 u‖ ≤ ‖toLp 2 (u+t • v)‖ + ‖t • toLp 2 v‖ at h
  rw [norm_smul,Real.norm_eq_abs] at h
  exact h

theorem trial_bound {t : ℝ} (ht : |t| ≤ width J n) :
    magnitude (standing J (angle J n)) ≤ 2*magnitude (trial J n t) := by
  have b : 0 ≤ magnitude (correction J (angle J n)) := norm_nonneg _
  unfold width at ht
  rw [le_div_iff₀ (by positivity)] at ht
  unfold trial
  linarith [magnitude_bound (standing J (angle J n)) (correction J (angle J n)) t,
    abs_nonneg t]

theorem energy_interval (hJ : 2 ≤ J) (h : 2*n ≤ J) {t : ℝ} (ht : |t| ≤ width J n) :
    ∃ b, TraceEnergy J t b ∧ |b - prediction J n t| ≤ errorFactor J n * |t|^3 := by
  have p := magnitude_pos (standing_ne h)
  have s := trial_bound ht
  have z : trial J n t ≠ 0 := by
    intro eq
    rw [eq,show magnitude (0 : Line J) = 0 from norm_zero] at s
    linarith
  obtain ⟨b,hb,e⟩ := certificate hJ n t z
  refine ⟨b,(trace_iff hJ t b).mpr hb,?_⟩
  rw [errorFactor,div_mul_eq_mul_div,le_div_iff₀ p]
  exact (mul_le_mul_of_nonneg_left s (abs_nonneg _)).trans (by linarith)

end
end Theory.PlaneWave
