import math.MassBins
import math.ConnectedSpectrum

/-!
# The common scalar mass measure and its smeared projections

A detector compares each finite mass bin against the on-shell intensity
of a test. The same raw mass counts serve all smearings. The connected
two-point function has a positive shell representation, while the mass
law of one smeared vector includes that test's response.
-/
namespace Theory
noncomputable section
open MeasureTheory Set SpinFrame WightmanDomain GramCompletion
  TranslationAlgebra ConnectedSpectrum
open scoped ENNReal

namespace LehmannReadings

abbrev Space := Fin 3 → ℝ

def energy (p : ℝ × Space) := Real.sqrt (p.1 + p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2)

def point (p : ℝ × Space) : Four := ![energy p,p.2 0,p.2 1,p.2 2]

theorem measurable_point : Measurable point := by
  apply measurable_pi_lambda
  intro i
  fin_cases i <;> simp [point,energy] <;> fun_prop

theorem mass (s : ℝ) (hs : 0 ≤ s) (q : Space) :
    0 ≤ point (s,q) 0 ∧ IsolatedMass.square (point (s,q)) = s := by
  refine ⟨Real.sqrt_nonneg _,?_⟩
  change -(-(Real.sqrt (s + q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)) ^ 2 +
    q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) = s
  rw [Real.sq_sqrt (by positivity)]
  ring

/-- Natural units with one common Fourier convention for the apparatus. -/
def gain (a : Four → ℂ) (p : ℝ × Space) :=
  ENNReal.ofReal (‖a (point p)‖^2 / (2 * energy p))

theorem measurable_gain {a : Four → ℂ} (ha : Measurable a) : Measurable (gain a) := by
  have e : Measurable energy := by unfold energy; fun_prop
  exact (((ha.comp measurable_point).norm.pow_const 2).div (measurable_const.mul e)).ennreal_ofReal

def rate (a : Four → ℂ) (U : Set Four) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ q : Space, (point ⁻¹' U).indicator (gain a) (s,q)

def inBin (ν : Measure Four) (U : Set Four) := (ν.restrict U).map IsolatedMass.square
end LehmannReadings

namespace LehmannReadings

variable {T : Type*} {N : Set ℝ → ℝ≥0∞} {a : T → Four → ℂ} {ν : T → Measure Four}

def mixture (ρ : Measure ℝ) (a : Four → ℂ) :=
  ((ρ.prod volume).withDensity (gain a)).map point

def timeKernel (L : Parameter) (p : Four) := Complex.exp (L p * Complex.I)

variable {ρ : Measure ℝ} [SigmaFinite ρ] (counts : ∀ s, MeasurableSet s → ρ s = N s)
    (ha : ∀ f, Measurable (a f))
    (bins : ∀ f U, MeasurableSet U → MassBins.Bracket N (inBin (ν f) U) (rate (a f) U))

include counts ha bins in
theorem windows (f : T) [IsFiniteMeasure (ν f)] (U : Set Four) (hu : MeasurableSet U) :
    inBin (ν f) U = ρ.withDensity (rate (a f) U) := by
  have hf := (measurable_gain (ha f)).indicator (measurable_point hu)
  let : IsFiniteMeasure (inBin (ν f) U) := by unfold inBin; infer_instance
  exact MassBins.recover counts hf.lintegral_prod_right' (bins f U hu)

include counts ha bins in
theorem smeared (f : T) [IsFiniteMeasure (ν f)] :
    IsolatedMass.masses (ν f) = ρ.withDensity (rate (a f) univ) := by
  simpa only [inBin,Measure.restrict_univ,IsolatedMass.masses] using windows counts ha bins f univ .univ

include counts ha bins in
theorem momentum (f : T) [IsFiniteMeasure (ν f)] :
    ν f = mixture (ρ) (a f) := by
  apply Measure.ext
  intro U hu
  have eq := congrArg (fun μ : Measure ℝ => μ univ) (windows counts ha bins f U hu)
  simp only [inBin,Measure.map_apply IsolatedMass.measurable MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ,withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ] at eq
  have hf := (measurable_gain (ha f)).indicator (measurable_point hu)
  rw [mixture,Measure.map_apply measurable_point hu,withDensity_apply _ (measurable_point hu),
    ← lintegral_indicator (measurable_point hu),lintegral_prod _ hf.aemeasurable]
  exact eq

include counts ha bins in
theorem integrate (f : T) [IsFiniteMeasure (ν f)] (L : Parameter) :
    charFunDual (ν f) L =
    ∫ s, ∫ q : Space, (gain (a f) (s,q)).toReal • timeKernel L (point (s,q))
      ∂volume ∂ρ := by
  let μ := (ρ.prod volume).withDensity (gain (a f))
  have hi : Integrable (timeKernel L) (ν f) := by
    refine (integrable_const (1:ℝ)).mono' (by unfold timeKernel; fun_prop) ?_
    filter_upwards with p
    simp [timeKernel,Complex.norm_exp]
  have hm : Integrable (timeKernel L) (μ.map point) := by
    rw [momentum counts ha bins f] at hi
    exact hi
  have hg := measurable_gain (ha f)
  have fin : ∀ᵐ x ∂ρ.prod (volume : Measure Space), gain (a f) x < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hf := (integrable_withDensity_iff_integrable_smul' hg fin).mp
    (hm.comp_measurable measurable_point)
  change (∫ p, timeKernel L p ∂ν f) = _
  rw [momentum counts ha bins f,mixture,integral_map measurable_point.aemeasurable
    hm.aestronglyMeasurable,integral_withDensity_eq_integral_toReal_smul hg fin]
  exact integral_prod _ hf

variable [MulAction Shift T] {w : Moments T} {M : Model w.core}
  (D : Motion M Shift)
  (h : ∀ l r : List T, Continuous (fun g : Shift => w.W (l ++ r.map (g • ·))))

def signal (f : T) := JointMomentum.law (translations D h) (excitation M f)

instance finite (f : T) : IsFiniteMeasure (signal D h f) := by unfold signal; infer_instance
end LehmannReadings
end
end Theory
