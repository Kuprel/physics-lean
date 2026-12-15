import FromAxioms.ThermalImages

/-!
# The accelerated spectral weights

The positive frequencies are the same null coordinates used for the
spacetime vacuum. Summing the damped images is justified in L¹ even at
the low-frequency endpoint. The undamped boundary will need smearing.
-/

namespace FromAxioms.ThermalDensity
noncomputable section
open MeasureTheory Real VacuumModes VacuumTest Filter

abbrev Mode := ℝ × ℝ
def energy (v : Mode) := v.1 + v.2
def boltz (ε : ℝ) (v : Mode) := exp (-ε * energy v)
def density (β ε : ℝ) (v : Mode) := boltz ε v / (1 - boltz β v)

theorem energy_pos : ∀ᵐ v ∂quadrant, 0 < energy v := by
  filter_upwards [admissible] with v hv using add_pos hv.1 hv.2

theorem boltz_lt {β : ℝ} (hb : 0 < β) {v : Mode} (hv : 0 < energy v) :
    boltz β v < 1 :=
  Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hb) hv)

theorem boltz_split (ε : ℝ) (v : Mode) :
    boltz ε v = exp (-ε * v.1) * exp (-ε * v.2) := by
  rw [boltz, energy, mul_add, exp_add]

theorem finite_boltz {ε : ℝ} (he : 0 < ε) : Integrable (boltz ε) quadrant := by
  have h := integrableOn_exp_mul_Ioi (neg_neg_of_pos he) 0
  simp_rw [funext (boltz_split ε)]
  exact h.mul_prod h

theorem mass {ε : ℝ} (he : 0 < ε) : (∫ v, boltz ε v ∂quadrant) = (ε^2)⁻¹ := by
  simp_rw [boltz_split, quadrant]
  rw [integral_prod_mul (fun x => exp (-ε * x)) (fun y => exp (-ε * y)),
    integral_exp_mul_Ioi (neg_neg_of_pos he)]
  simp [sq]

variable {β ε : ℝ}

theorem series (hb : 0 < β) (he : 0 < ε) :
    Summable (fun n : ℕ => ∫ v, boltz (ε + n * β) v ∂quadrant) := by
  have h := (Real.summable_nat_pow_inv.mpr (show 1 < 2 by decide)).mul_right (β^2)⁻¹
  apply h.of_norm_bounded_eventually_nat
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [mass (by positivity), Real.norm_eq_abs, abs_of_pos (by positivity), ← mul_inv, ← mul_pow]
  rw [inv_le_inv₀ (by positivity) (by positivity)]
  gcongr
  linarith

theorem geometric (hb : 0 < β) (ε : ℝ) {v : Mode} (hv : 0 < energy v) :
    HasSum (fun n : ℕ => boltz (ε + n * β) v) (density β ε v) := by
  rw [density, div_eq_mul_inv]
  refine ((hasSum_geometric_of_lt_one (exp_pos _).le (boltz_lt hb hv)).mul_left
    (boltz ε v)).congr_fun fun n => ?_
  unfold boltz
  rw [← exp_nat_mul, ← exp_add]
  congr 1
  ring

theorem density_integrable (hb : 0 < β) (he : 0 < ε) :
    Integrable (density β ε) quadrant := by
  have hi (n : ℕ) := finite_boltz (by positivity : 0 < ε + n * β)
  have hs := series hb he
  have h := hasSum_integral_of_summable_integral_norm hi (by
    simpa [Real.norm_eq_abs, boltz, abs_of_pos] using hs)
  have hp := hs.tsum_pos (fun n => by rw [mass (by positivity)]; positivity)
    0 (by rw [mass (by positivity)]; positivity)
  rw [h.tsum_eq] at hp
  have hk : Integrable (fun v => ∑' n : ℕ, boltz (ε + n * β) v) quadrant := by
    by_contra hn
    rw [integral_undef hn] at hp
    exact lt_irrefl 0 hp
  apply hk.congr
  filter_upwards [energy_pos] with v hv using (geometric hb ε hv).tsum_eq

theorem density_pos (hb : 0 < β) (ε : ℝ) {v : Mode} (hv : 0 < energy v) :
    0 < density β ε v :=
  div_pos (exp_pos _) (sub_pos.mpr (boltz_lt hb hv))

theorem density_mono (hb : 0 < β) {δ : ℝ} (h : δ ≤ ε) {v : Mode} (hv : 0 < energy v) :
    density β ε v ≤ density β δ v :=
  div_le_div_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) hv.le))
    (sub_pos.mpr (boltz_lt hb hv)).le

theorem jump (hb : 0 < β) {v : Mode} (hv : 0 < energy v) :
    density β 0 v = 1 + density β β v := by
  have hn := (sub_pos.mpr (boltz_lt hb hv)).ne'
  rw [density, density, show boltz 0 v = 1 by simp [boltz]]
  field_simp
  ring

theorem planck (hb : 0 < β) {v : Mode} (hv : 0 < energy v) :
    density β β v = 1 / (exp (β * energy v) - 1) := by
  rw [density, boltz, neg_mul, exp_neg]
  have h := Real.one_lt_exp_iff.mpr (mul_pos hb hv)
  field_simp

end
end FromAxioms.ThermalDensity
