import FromAxioms.ThermalDensity

/-!
# Frequency resolution of the scalar correlator in the strip

At finite regulator the two images have absolutely integrable geometric
expansions. The Bose factor here is obtained by summing those images.
-/

namespace FromAxioms.ThermalSpectrum
noncomputable section
open MeasureTheory Real VacuumModes VacuumTest ThermalDensity ThermalImages
open scoped SchwartzMap

def backward : Separation ℝ where
  t x := -x
  r _ := 0
  u := -1
  ht := continuous_id.neg
  hr := continuous_const
  move := by intros; simp [add_comm]
  fixed := by intros; rfl

theorem exponential (ε : ℝ) (v : Mode) :
    VacuumBoundary.damping ε v = (boltz ε v : ℂ) := by
  rcases v with ⟨p,q⟩
  simp only [VacuumBoundary.damping, frequency, boltz, energy, Complex.ofReal_exp]
  congr 1
  push_cast
  linear_combination ε * (p + q) * Complex.I_sq

theorem plane (s ε : ℝ) (v : Mode) :
    wave (shifted s ε) 0 v = (boltz ε v : ℂ) * phase inertial v s :=
  (VacuumBoundary.separate inertial ε v s).trans (by rw [exponential])

def spectrum (β ε s : ℝ) :=
  (∫ v, (density β ε v : ℂ) * phase inertial v s ∂quadrant) / (4 * (π : ℂ)^2)

theorem expansion_one {β ε : ℝ} (hb : 0 < β) (he : 0 < ε) (s : ℝ) :
    HasSum (fun n : ℕ => modes (shifted s (ε + n * β)) 0) (spectrum β ε s) := by
  have hi (n : ℕ) : Integrable (wave (shifted s (ε + n * β)) 0) quadrant :=
    (two_point (z := shifted s (ε + n * β)) (by
      simp [shifted]
      linarith [show 0 ≤ (n : ℝ) * β by positivity]) 0).1
  have hs : Summable (fun n : ℕ => ∫ v, ‖wave (shifted s (ε + n * β)) 0 v‖ ∂quadrant) := by
    simpa only [plane, norm_mul, phase_unit, mul_one, Complex.norm_real,
      Real.norm_eq_abs, boltz, abs_of_pos (exp_pos _)] using series hb he
  have h := hasSum_integral_of_summable_integral_norm hi hs
  have hv : (∫ v, ∑' n : ℕ, wave (shifted s (ε + n * β)) 0 v ∂quadrant) =
      ∫ v, (density β ε v : ℂ) * phase inertial v s ∂quadrant := by
    apply integral_congr_ae
    filter_upwards [energy_pos] with v hp
    simp_rw [plane]
    exact ((Complex.ofRealCLM.hasSum (geometric hb ε hp)).mul_right (phase inertial v s)).tsum_eq
  rw [hv] at h
  exact h.div_const _

theorem resolve {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) (hb : ε < period a)
    {s : ℝ} (hs : s ≠ 0) :
    accelerated a (shifted s ε) =
      spectrum (period a) ε s + spectrum (period a) (period a - ε) (-s) :=
  (expansion ha he hb hs).unique ((expansion_one (he.trans hb) he s).add
    (expansion_one (he.trans hb) (sub_pos.mpr hb) (-s)))

local instance : SigmaFinite quadrant := by unfold quadrant; infer_instance

variable (D : Separation ℝ) (f : 𝓢(ℝ, ℂ))

def pair (β ε : ℝ) :=
  (∫ v, (density β ε v : ℂ) * amplitude D f v ∂quadrant) / (4 * (π : ℂ)^2)

theorem interchange {β ε : ℝ} (hb : 0 < β) (he : 0 < ε) (hr : ∀ x, D.r x = 0) :
    Integrable (fun s => spectrum β ε (D.t s) * f s) ∧
    (∫ s, spectrum β ε (D.t s) * f s) = pair D f β ε := by
  let F := fun s v => (density β ε v : ℂ) * (phase D v s * f s)
  have hd := density_integrable hb he
  have hi : Integrable (Function.uncurry F) (volume.prod quadrant) := by
    have ht := D.ht
    have hrc := D.hr
    apply (f.integrable.norm.mul_prod hd.norm).mono'
    · apply Measurable.aestronglyMeasurable
      unfold Function.uncurry F density boltz energy phase wave
      fun_prop
    filter_upwards with p
    simp only [Function.uncurry, F, norm_mul, phase_unit, one_mul, Complex.norm_real]
    exact le_of_eq (mul_comm _ _)
  have hs : (fun s => spectrum β ε (D.t s) * f s) =
      fun s => (∫ v, F s v ∂quadrant) / (4 * (π : ℂ)^2) := by
    funext s
    rw [spectrum, div_mul_eq_mul_div, ← integral_mul_const]
    simp only [F, phase, hr, inertial, id_eq, mul_assoc]
  rw [hs]
  refine ⟨hi.integral_prod_left.div_const _, ?_⟩
  rw [integral_div, integral_integral_swap (f := F) hi]
  unfold pair
  congr 1
  apply integral_congr_ae
  filter_upwards with v
  exact integral_const_mul _ _

end
end FromAxioms.ThermalSpectrum
