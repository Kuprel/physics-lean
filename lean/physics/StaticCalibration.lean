import physics.StaticConditions
import math.PowerCalibration

/-!
# Static conditions and the calibration of a response

E1–E4 are compatible with every positive integer decay power and
every positive leading coefficient. The pair, charges, radii, screens
and admissible designs can be held fixed throughout.
-/
namespace Theory.StaticExperiments
open ExperimentalConditions PowerTails Filter Topology
noncomputable section

theorem static_calibration {k : ℕ} {a : ℝ} (hk : 0 < k) (ha : 0 < a) :
    let T := scaledPower k a
    (E1 T ∧ E2 T ∧ E3 T ∧ E4 T) ∧
      ∀ j : ℕ, ∀ b : ℝ, b ≠ 0 →
        (Calibrated (fun _ => 1) T.bare j b ↔ j = k ∧ b = a) := by
  intro T
  have h : Tendsto (fun r : ℝ => r ^ k * T.bare T.pair r) atTop (𝓝 a) := constant_times k a
  obtain ⟨h24,h25⟩ := static_of_leading_term (T := T) hk ha.ne' h
  refine ⟨⟨?_,h24,h25,E4.transparent (fun _ _ _ _ => rfl)⟩,?_⟩
  · intro r hr
    have : 0 < r := lt_trans (by norm_num [T,scaledPower,response,clearance,inversePower]) hr
    exact mul_nonneg ha.le (pow_nonneg (inv_nonneg.mpr this.le) _)
  · intro j b hb
    constructor
    · intro q
      have p := q T.pair one_pos
      rw [mul_one] at p
      exact (scaled_iff ha.ne' h hb).mp p
    · rintro ⟨rfl,rfl⟩ s _
      rw [mul_one]
      exact h

/-- Any two distinct positive exponents give opposite answers to
the same question about a nonzero leading coefficient. -/
theorem exponent_undetermined {j k : ℕ} (hj : 0 < j) (hk : 0 < k) (ne : j ≠ k) :
    let U := inversePower j
    let V := inversePower k
    (E1 U ∧ E2 U ∧ E3 U ∧ E4 U) ∧
    (E1 V ∧ E2 V ∧ E3 V ∧ E4 V) ∧
    (∃ a : ℝ, 0 < a ∧ Calibrated (fun _ => 1) U.bare j a) ∧
    ¬ (∃ a : ℝ, 0 < a ∧ Calibrated (fun _ => 1) V.bare j a) :=
  ⟨inversePower_facts hj,inversePower_facts hk,(power_calibration j j).mpr rfl,
    fun h => ne ((power_calibration k j).mp h)⟩

end
end Theory.StaticExperiments
