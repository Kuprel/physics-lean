import FromAxioms.KMSBoundary

/-!
# Normalized continuum packets in the accelerated state

Work in L²(dp dq) with the azimuth already integrated. The domain
requires finite mean number because the Planck multiplier is unbounded
near zero. The relative phase is absorbed into the second mode.
-/

namespace FromAxioms.ThermalPacket
noncomputable section
open MeasureTheory Real VacuumModes ThermalDensity
open scoped InnerProductSpace ComplexConjugate

abbrev H := Lp ℂ 2 quadrant

structure Packet (β : ℝ) where
  f : Mode → ℂ
  measurable : Measurable f
  unit : (∫ v, ‖f v‖^2 ∂quadrant) = 1
  finite : Integrable (fun v => density β β v * ‖f v‖^2) quadrant

variable {β : ℝ} (hb : 0 < β) (P : Packet β)

theorem square : Integrable (fun v => ‖P.f v‖^2) quadrant := by
  by_contra h
  exact zero_ne_one ((integral_undef h).symm.trans P.unit)

theorem one_particle : MemLp P.f 2 quadrant :=
  (memLp_two_iff_integrable_sq_norm P.measurable.aestronglyMeasurable).mpr (square P)

abbrev power (ε : ℝ) (v : Mode) := density β ε v * ‖P.f v‖^2

include hb in
theorem difference :
    power P 0 =ᵐ[quadrant] fun v => ‖P.f v‖^2 + power P β v := by
  filter_upwards [energy_pos] with v hv
  simp [power, jump hb hv, add_mul]

include hb in
theorem finite_zero : Integrable (power P 0) quadrant :=
  ((square P).add P.finite).congr (difference hb P).symm

include hb in
theorem nonzero (ε : ℝ) (hi : Integrable (power P ε) quadrant) :
    (∫ v, power P ε v ∂quadrant) ≠ 0 := by
  have hp : 0 ≤ᵐ[quadrant] power P ε := by
    filter_upwards [energy_pos] with v hv
    exact mul_nonneg (density_pos hb ε hv).le (sq_nonneg _)
  intro h
  have hz := (integral_eq_zero_iff_of_nonneg_ae hp hi).mp h
  apply one_ne_zero (α := ℝ)
  rw [← P.unit, ← integral_zero (α := Mode) (G := ℝ) (μ := quadrant)]
  apply integral_congr_ae
  filter_upwards [energy_pos, hz] with v hv h0
  exact (mul_eq_zero.mp h0).resolve_left (density_pos hb ε hv).ne'

def profile (ε : ℝ) (b : Bool) (v : Mode) :=
  (√(density β ε v) : ℂ) * (if b then conj (P.f v) else P.f v)

include hb in
theorem norm_profile (ε : ℝ) (b : Bool) :
    (fun v => ‖profile P ε b v‖^2) =ᵐ[quadrant] power P ε := by
  filter_upwards [energy_pos] with v hv
  cases b <;> simp [profile, mul_pow, power, Real.sq_sqrt (density_pos hb ε hv).le]

include hb in
theorem domain (ε : ℝ) (b : Bool) (hi : Integrable (power P ε) quadrant) :
    MemLp (profile P ε b) 2 quadrant := by
  have hf := P.measurable
  have hm : Measurable (profile P ε b) := by
    unfold profile density boltz energy
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    (hi.congr (norm_profile hb P ε b).symm)

def vector (hb : 0 < β) (P : Packet β) (ε : ℝ) (b : Bool)
    (hi : Integrable (power P ε) quadrant) : H := (domain hb P ε b hi).toLp _

theorem spectrum_norm (hb : 0 < β) (P : Packet β) (ε : ℝ) (b : Bool)
    (hi : Integrable (power P ε) quadrant) :
    ‖vector hb P ε b hi‖^2 = ∫ v, power P ε v ∂quadrant := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, ← integral_complex_ofReal]
  have hs : ⟪vector hb P ε b hi, vector hb P ε b hi⟫_ℂ = (↑‖vector hb P ε b hi‖ : ℂ)^2 :=
    inner_self_eq_norm_sq_to_K _
  rw [← hs, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(domain hb P ε b hi).coeFn_toLp, norm_profile hb P ε b] with v hv hv'
  rw [inner_self_eq_norm_sq_to_K, vector, hv, ← hv', Complex.ofReal_pow]
  rfl

def positive (hb : 0 < β) (P : Packet β) := vector hb P 0 false (finite_zero hb P)
def negative (hb : 0 < β) (P : Packet β) := vector hb P β true P.finite

theorem normalized (hb : 0 < β) (P : Packet β) :
    ‖positive hb P‖^2 - ‖negative hb P‖^2 = 1 := by
  rw [positive, negative, spectrum_norm, spectrum_norm, integral_congr_ae (difference hb P),
    integral_add (square P) P.finite, P.unit]
  exact add_sub_cancel_right _ _

theorem nonzero_pair (hb : 0 < β) (P : Packet β) :
    positive hb P ≠ 0 ∧ negative hb P ≠ 0 := by
  have aux (ε : ℝ) (b : Bool) (hi : Integrable (power P ε) quadrant) :
      vector hb P ε b hi ≠ 0 := by
    intro h
    apply nonzero hb P ε hi
    rw [← spectrum_norm hb P ε b hi, h, norm_zero]
    norm_num
  exact ⟨aux _ _ _, aux _ _ _⟩

theorem count (hb : 0 < β) (P : Packet β) :
    ‖negative hb P‖^2 =
      ∫ v, ‖P.f v‖^2 / (exp (β * energy v) - 1) ∂quadrant := by
  rw [negative, spectrum_norm]
  apply integral_congr_ae
  filter_upwards [energy_pos] with v hv
  rw [power, planck hb hv, one_div, inv_mul_eq_div]

/-- A normalized packet that reaches arbitrarily small frequencies. -/
theorem exists_packet (hb : 0 < β) : Nonempty (Packet β) := by
  let f := fun v : Mode => (√(boltz 1 v) : ℂ)
  have hs (v) : ‖f v‖^2 = boltz 1 v := by
    simp [f, sq_sqrt (show 0 ≤ boltz 1 v from (exp_pos _).le)]
  have hm : Measurable f := by unfold f boltz energy; fun_prop
  refine ⟨⟨f, hm, ?_, ?_⟩⟩
  · simp_rw [hs]
    rw [mass one_pos]
    norm_num
  · apply (density_integrable hb hb).mono
    · apply Measurable.aestronglyMeasurable
      unfold density boltz energy
      fun_prop
    filter_upwards [energy_pos] with v hv
    rw [hs, norm_mul, Real.norm_eq_abs (boltz _ _), abs_of_pos (show 0 < boltz 1 v from exp_pos _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (boltz_lt one_pos hv).le

end
end FromAxioms.ThermalPacket
