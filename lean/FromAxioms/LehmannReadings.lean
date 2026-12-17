import FromAxioms.MassBins
import FromAxioms.ConnectedSpectrum

/-!
# The common scalar mass measure and its smeared projections

A detector compares each finite mass bin against the on-shell intensity
of a test. The same raw mass counts serve all smearings. The connected
two-point function has a positive shell representation, while the mass
law of one smeared vector includes that test's response.
-/
namespace FromAxioms
noncomputable section
open MeasureTheory Set SourceNode SpinFrame WightmanDomain GramCompletion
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

/-- These are two inequalities for each bin and constant comparator.
The first meter measures the vacuum-subtracted excitation. -/
structure SourceNode.A19.shellMeter {T : Type*} (N : Set ℝ → ℝ≥0∞)
    (a : T → Four → ℂ) (ν : T → Measure Four) : Prop where
  measurable : ∀ f, Measurable (a f)
  bins : ∀ f U, MeasurableSet U → MassBins.Bracket N (LehmannReadings.inBin (ν f) U)
    (LehmannReadings.rate (a f) U)

namespace LehmannReadings

variable {T : Type*} {N : Set ℝ → ℝ≥0∞} {a : T → Four → ℂ} {ν : T → Measure Four}
  (c : A19.massCounter N) (meter : A19.shellMeter N a ν)

include meter in
theorem windows (f : T) [IsFiniteMeasure (ν f)] (U : Set Four) (hu : MeasurableSet U) :
    inBin (ν f) U = (MassBins.measure c).withDensity (rate (a f) U) := by
  have hf := (measurable_gain (meter.measurable f)).indicator (measurable_point hu)
  let : IsFiniteMeasure (inBin (ν f) U) := by unfold inBin; infer_instance
  exact MassBins.recover c hf.lintegral_prod_right' (meter.bins f U hu)

include meter in
theorem smeared (f : T) [IsFiniteMeasure (ν f)] :
    IsolatedMass.masses (ν f) = (MassBins.measure c).withDensity (rate (a f) univ) := by
  simpa only [inBin,Measure.restrict_univ,IsolatedMass.masses] using windows c meter f univ .univ

def mixture (ρ : Measure ℝ) (a : Four → ℂ) :=
  ((ρ.prod volume).withDensity (gain a)).map point

include meter in
theorem momentum (f : T) [IsFiniteMeasure (ν f)] :
    ν f = mixture (MassBins.measure c) (a f) := by
  apply Measure.ext
  intro U hu
  have eq := congrArg (fun μ : Measure ℝ => μ univ) (windows c meter f U hu)
  simp only [inBin,Measure.map_apply IsolatedMass.measurable MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ,withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ] at eq
  have hf := (measurable_gain (meter.measurable f)).indicator (measurable_point hu)
  rw [mixture,Measure.map_apply measurable_point hu,withDensity_apply _ (measurable_point hu),
    ← lintegral_indicator (measurable_point hu),lintegral_prod _ hf.aemeasurable]
  exact eq

def timeKernel (L : Parameter) (p : Four) := Complex.exp (L p * Complex.I)

include meter in
theorem integrate (f : T) [IsFiniteMeasure (ν f)] (L : Parameter) :
    charFunDual (ν f) L =
    ∫ s, ∫ q : Space, (gain (a f) (s,q)).toReal • timeKernel L (point (s,q))
      ∂volume ∂MassBins.measure c := by
  let ρ := MassBins.measure c
  let μ := (ρ.prod volume).withDensity (gain (a f))
  have hi : Integrable (timeKernel L) (ν f) := by
    refine (integrable_const (1:ℝ)).mono' (by unfold timeKernel; fun_prop) ?_
    filter_upwards with p
    simp [timeKernel,Complex.norm_exp]
  have hm : Integrable (timeKernel L) (μ.map point) := by
    rw [momentum c meter f] at hi
    exact hi
  have hg := measurable_gain (meter.measurable f)
  have fin : ∀ᵐ x ∂ρ.prod (volume : Measure Space), gain (a f) x < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hf := (integrable_withDensity_iff_integrable_smul' hg fin).mp
    (hm.comp_measurable measurable_point)
  change (∫ p, timeKernel L p ∂ν f) = _
  rw [momentum c meter f,mixture,integral_map measurable_point.aemeasurable
    hm.aestronglyMeasurable,integral_withDensity_eq_integral_toReal_smul hg fin]
  exact integral_prod _ hf

variable [MulAction Shift T] {w : Moments T} {M : Model w.core}
  (D : Motion M Shift)
  (h : ∀ l r : List T, Continuous (fun g : Shift => w.W (l ++ r.map (g • ·))))

def signal (f : T) := JointMomentum.law (translations D h) (excitation M f)

instance finite (f : T) : IsFiniteMeasure (signal D h f) := by unfold signal; infer_instance

include c in
theorem kallen_lehmann (scan : A19.shellMeter N a (signal D h)) :
    ∃ ρ : Measure ℝ, IsFiniteMeasureOnCompacts ρ ∧ (∀ᵐ s ∂ρ, 0 ≤ s) ∧
      (∀ B, MeasurableSet B → ρ B = N B) ∧ ∀ f,
      IsolatedMass.masses (signal D h f) = ρ.withDensity (rate (a f) univ) ∧
      ∀ L, twoPoint w f L =
        ∫ s, ∫ q : Space, (gain (a f) (s,q)).toReal • timeKernel L (point (s,q)) ∂volume ∂ρ := by
  refine ⟨MassBins.measure c,inferInstance,MassBins.support c,fun _ => MassBins.count c,
    fun f => ⟨smeared c scan f,fun L => ?_⟩⟩
  exact (connected_fourier D h f L).symm.trans (integrate c scan f L)

/-- Remove the known detector response from the mass law of the
vacuum-subtracted vector. Only masses invisible to this particular
smearing have to be left out. -/
theorem recover_masses (scan : A19.shellMeter N a (signal D h)) (f : T) :
    (IsolatedMass.masses (signal D h f)).withDensity (fun s => (rate (a f) univ s)⁻¹) =
    (MassBins.measure c).restrict {s | rate (a f) univ s ≠ 0} := by
  let r := rate (a f) univ
  let ρ := MassBins.measure c
  have hr : Measurable r :=
    ((measurable_gain (scan.measurable f)).indicator
      (measurable_point MeasurableSet.univ)).lintegral_prod_right'
  have hs : MeasurableSet {s | r s ≠ 0} := (hr (measurableSet_singleton 0)).compl
  have lim : (∫⁻ s, r s ∂ρ) ≠ ∞ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ]
    change (MassBins.measure c).withDensity (rate (a f) univ) univ ≠ ∞
    rw [← smeared c scan f,IsolatedMass.masses]
    exact measure_ne_top _ _
  rw [smeared c scan f]
  change (ρ.withDensity r).withDensity r⁻¹ = ρ.restrict {s | r s ≠ 0}
  rw [← withDensity_mul ρ hr hr.inv,← withDensity_indicator_one hs]
  apply withDensity_congr_ae
  filter_upwards [ae_lt_top hr lim] with s fin
  by_cases z : r s = 0
  · simp [z]
  · rw [indicator_of_mem (show s ∈ {s | r s ≠ 0} from z),Pi.mul_apply,Pi.inv_apply,
      ENNReal.mul_inv_cancel z fin.ne,Pi.one_apply]

theorem identify (scan : A19.shellMeter N a (signal D h)) (f : T)
    (seen : ∀ᵐ s ∂MassBins.measure c, rate (a f) univ s ≠ 0) :
    (IsolatedMass.masses (signal D h f)).withDensity (fun s => (rate (a f) univ s)⁻¹) =
    MassBins.measure c := by
  rw [recover_masses c D h scan f]
  exact Measure.restrict_eq_self_of_ae_mem seen

theorem projection (scan : A19.shellMeter N a (signal D h)) (f : T)
    (B : Set ℝ) (hb : MeasurableSet B) :
    ‖JointMomentum.P (translations D h) (IsolatedMass.measurable hb) (excitation M f)‖^2 =
    (∫⁻ s in B, rate (a f) univ s ∂MassBins.measure c).toReal := by
  have e := congrArg (fun μ : Measure ℝ => μ B) (smeared c scan f)
  simp only [IsolatedMass.masses,Measure.map_apply IsolatedMass.measurable hb,
    withDensity_apply _ hb] at e
  rw [(JointMomentum.spectral (translations D h)).2.2.2.2.1,Measure.real_def,← e]
  rfl

end LehmannReadings
end
end FromAxioms
