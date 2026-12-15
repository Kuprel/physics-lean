import FromAxioms.TimeSmearing
import FromAxioms.VacuumNormalization

/-!
# Smearing the massless positive-frequency modes in spacetime

For a general Schwartz test the coefficient is absolutely integrable on
the frequency quadrant, even after removing the regulator.
-/

namespace FromAxioms.VacuumTest
noncomputable section
open MeasureTheory Set VacuumModes VacuumNormalization TimeSmearing
open scoped SchwartzMap

abbrev Event := ℝ × Space
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A separation with one coordinate along time. This includes the
full spacetime and the restriction to a fixed spatial point. -/
structure Separation (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  t : E → ℝ
  r : E → ℝ
  u : E
  ht : Continuous t
  hr : Continuous r
  move : ∀ x (s : ℝ), t (x + s • u) = t x + s
  fixed : ∀ x (s : ℝ), r (x + s • u) = r x

def spacetime : Separation Event where
  t := Prod.fst
  r x := ‖x.2‖
  u := (1,0)
  ht := continuous_fst
  hr := continuous_snd.norm
  move := by intros; simp
  fixed := by intros; simp

def inertial : Separation ℝ where
  t := id
  r _ := 0
  u := 1
  ht := continuous_id
  hr := continuous_const
  move := by intros; simp
  fixed := by intros; rfl

variable (D : Separation E)

def phase (v : ℝ × ℝ) (x : E) := wave (D.t x) (D.r x) v

theorem phase_cont (v) : Continuous (phase D v) := by
  have := D.ht
  have hr := D.hr
  unfold phase wave
  fun_prop

theorem phase_unit (v x) : ‖phase D v x‖ = 1 := by
  rcases v with ⟨p,q⟩
  simp [phase, frequency, Complex.norm_exp]

theorem phase_time (v : ℝ × ℝ) (x : E) :
    HasLineDerivAt ℝ (phase D v) (-Complex.I * ((v.1 + v.2 : ℝ) : ℂ) * phase D v x) x D.u := by
  rcases v with ⟨p,q⟩
  unfold HasLineDerivAt
  simp only [phase, frequency, D.move, D.fixed]
  have h := (((((hasDerivAt_id' (0 : ℝ)).const_add (D.t x)).ofReal_comp.mul_const
    ((p : ℂ) + q)).sub_const (↑(D.r x) * ((p : ℂ) - q))).const_mul (-Complex.I)).cexp
  convert h using 1 <;> first | rfl | (simp; exact mul_comm _ _)

theorem admissible : ∀ᵐ v ∂quadrant, 0 < v.1 ∧ 0 < v.2 := by
  rw [quadrant, Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)

def weight (v : ℝ × ℝ) := (1 + v.1^2)⁻¹ * (1 + v.2^2)⁻¹

theorem finite_weight : Integrable weight quadrant :=
  integrable_inv_one_add_sq.integrableOn.mul_prod integrable_inv_one_add_sq.integrableOn

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure]

def amplitude (f : 𝓢(E, ℂ)) (v : ℝ × ℝ) := coefficient (phase D v) f
def bound (f : 𝓢(E, ℂ)) := ‖(fourth D.u f).toLp 1 volume‖

theorem amplitude_measurable (f : 𝓢(E, ℂ)) : StronglyMeasurable (amplitude D f) := by
  have ht := D.ht
  have hr := D.hr
  apply StronglyMeasurable.integral_prod_right
    (f := fun (v : ℝ × ℝ) (x : E) => phase D v x * f x)
  apply Continuous.stronglyMeasurable
  unfold Function.uncurry phase wave
  fun_prop

theorem amplitude_bound (f : 𝓢(E, ℂ)) :
    ∀ᵐ v ∂quadrant, ‖amplitude D f v‖ ≤ weight v * bound D f := by
  filter_upwards [admissible] with v hv
  obtain ⟨hp, hq⟩ := hv
  have h := decay (phase_cont D v) (phase_unit D v) (phase_time D v) f
  have h₁ : (1 + v.1^2) * (1 + v.2^2) ≤ (1 + (v.1 + v.2))^4 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, sq ((1 + (v.1 + v.2))^2)]
    apply mul_le_mul _ _ (by positivity) (by positivity) <;> nlinarith
  rw [weight, ← mul_inv, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)).trans h

theorem finite (f : 𝓢(E, ℂ)) : Integrable (amplitude D f) quadrant :=
  (finite_weight.mul_const (bound D f)).mono' (amplitude_measurable D f).aestronglyMeasurable
    (amplitude_bound D f)

end
end FromAxioms.VacuumTest
