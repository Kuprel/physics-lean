import FromAxioms.Charges
import FromAxioms.PhotonSource
import FromAxioms.PhysicalInputs

/-!
# Matter content and operational readings

Charge cancellation tests a proposed matter list. A calibrated
thermometer can be specified by a ratio of two measured rates at
one nonzero gap. The least period alone has no temperature scale.
-/
namespace FromAxioms.MatterCalibration
noncomputable section
open Charges PhysicalInputs Filter Topology

/-- The same source data and the same four anomaly cancellations allow
both the five multiplets and an additional right-handed neutrino. -/
theorem content :
    PhotonSource.physics 1 ∧ Consistent (family (2/3) (-1)) ∧
    Consistent (familyWithNeutrino (2/3) (-1)) ∧
    ∀ q r, familyWithNeutrino (2/3) (-1) ≠ family q r := by
  refine ⟨PhotonSource.light_mode_undetermined.2.1,(charges_forced _ _).mpr ⟨rfl,rfl⟩,
    (charges_with_right_handed_neutrino _ _).mpr (by norm_num),?_⟩
  intro q r h
  have bad := congrArg List.length h
  simp [familyWithNeutrino,family] at bad

/-- A bounded unshifted amplitude is enough for the converse to the
contrast test. No phase limit and no bound on each summand is used. -/
theorem intensity (x y : ℕ → ℂ) {B : ℝ} (bounded : ∀ n, ‖x n‖ ≤ B)
    (cancel : Tendsto y atTop (𝓝 0)) (c : ℂ) :
    Tendsto (fun n => ‖x n + c * y n‖^2 - ‖x n‖^2) atTop (𝓝 0) := by
  have small : Tendsto (fun n => ‖c * y n‖) atTop (𝓝 0) := by
    simpa using (cancel.const_mul c).norm
  have cross : Tendsto (fun n => inner ℝ (x n) (c * y n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => B * ‖c * y n‖) ?_ ?_
    · intro n
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (bounded n) (norm_nonneg _))
    · simpa using small.const_mul B
  have lim := (cross.const_mul 2).add (small.pow 2)
  simpa [norm_add_sq_real,add_assoc] using lim

/-- A diverging common offset can keep the individual changes nonzero
even when the signed shift tends to zero. -/
theorem offset (x : ℝ) (hx : 0 < x) :
    2 ≤ ‖(x:ℂ) + (x⁻¹:ℝ)‖^2 - ‖(x:ℂ)‖^2 := by
  rw [← Complex.ofReal_add,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,sq_abs,sq_abs]
  nlinarith [mul_inv_cancel₀ hx.ne',sq_nonneg x⁻¹]

/-- At one nonzero detector gap, equate the measured rate ratio
with the KMS and thermal detailed-balance ratios. -/
theorem thermometer (W : ℂ → ℂ) {T h k ω r : ℝ} (ht : 0 < T)
    (hk : 0 < k) (hw : 0 < ω)
    (instrument : r = Real.exp (-(h * ω) / (k * T)))
    (field : ∀ P : ℝ, IsLeast {b : ℝ | 0 < b ∧
      ∀ s : ℝ, s ≠ 0 → W (s + b * Complex.I) = W s} P → r = Real.exp (-(P * ω))) :
    ThermalReading W T h k := by
  intro P least
  have hp := least.1.1
  have eq := Real.exp_injective (instrument.symm.trans (field P least))
  rw [div_eq_iff (by positivity : k * T ≠ 0)] at eq
  rw [Unruh.kmsTemperature,eq_div_iff (by positivity : k * P ≠ 0)]
  apply mul_right_cancel₀ hw.ne'
  linear_combination eq

/-- A transition with nonzero charge transfer forces a charged species
regardless of anomaly tests or multiplicity. -/
theorem charged {ι : Type*} (q : ι → ℝ) {i j : ι} (transfer : q i - q j ≠ 0) :
    ∃ k, Charged (q k) := by
  by_cases hi : q i = 0
  · exact ⟨j,fun h => transfer (by rw [hi,h,sub_zero])⟩
  · exact ⟨i,hi⟩

theorem family_charged (q : ℝ) : Charged q ∨ Charged (down q) := by
  by_cases h : q = 0
  · exact Or.inr (by norm_num [Charged,down,h])
  · exact Or.inl h

end
end FromAxioms.MatterCalibration
