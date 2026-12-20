import math.SmoothMixture
import math.AnalyticSelection

/-!
# Analytic integrals of smooth test families

The coefficients are the integrals against the individual normalized
tests, divided by the factorial. Distinct coefficients guarantee
distinct entire functions of the mixing parameter.
-/
namespace Theory.SmoothMixture.Family
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}
  (F : Family K)

theorem series (t : ℝ) (x : X) :
    HasSum (fun n => (t^n / n.factorial : ℝ) • F.term n x) (F.mix t x) := by
  refine (Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖t‖) fun n => ?_).hasSum
  rw [norm_smul, norm_div, norm_pow, Real.norm_natCast]
  exact mul_le_of_le_one_right (by positivity) (F.unit n x)

def addend (u : X → ℂ) (z : ℂ) (n : ℕ) (x : X) :=
  (z^n / n.factorial : ℂ) * (F.term n x • u x)

theorem bound (u : X → ℂ) (z : ℂ) (n : ℕ) (x : X) :
    ‖F.addend u z n x‖ ≤ ‖z‖^n / n.factorial * K.indicator (fun x => ‖u x‖) x := by
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx, addend, norm_mul, norm_div, norm_pow, Complex.norm_natCast, norm_smul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (F.unit n x)) (by positivity)
  · simp [addend, F.outside _ _ hx, hx]

variable [MeasureSpace X] [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)]

def curve (u : X → ℂ) (z : ℂ) := ∫ x, ∑' n, F.addend u z n x

def coefficient (u : X → ℂ) (n : ℕ) := (∫ x, F.term n x • u x) / n.factorial

theorem expansion (hk : IsCompact K) {u : X → ℂ} (hu : Continuous u) :
    HasFPowerSeriesOnBall (F.curve u) (FormalMultilinearSeries.ofScalars ℂ (F.coefficient u)) 0 ∞ := by
  apply ScatteringResponse.entire
  intro z
  let b (n : ℕ) (x : X) := ‖z‖^n / n.factorial * K.indicator (fun x => ‖u x‖) x
  have hs (x : X) : Summable (fun n => b n x) :=
    (Real.summable_pow_div_factorial ‖z‖).mul_right _
  have hi : Integrable (K.indicator (fun x => ‖u x‖)) :=
    (integrable_indicator_iff hk.measurableSet).mpr (hu.norm.continuousOn.integrableOn_compact hk)
  have m : HasSum (fun n => ∫ x, F.addend u z n x) (F.curve u z) := by
    refine hasSum_integral_of_dominated_convergence b (fun i => ?_)
      (fun n => ae_of_all _ (F.bound u z n)) (ae_of_all _ hs) ?_ ?_
    · exact (continuous_const.mul ((F.smooth i).continuous.smul hu)).aestronglyMeasurable
    · simp only [b, tsum_mul_right]
      exact hi.const_mul _
    · exact ae_of_all _ (fun x => (Summable.of_norm_bounded (hs x)
        (fun i => F.bound u z i x)).hasSum)
  have e (n : ℕ) : (∫ x, F.addend u z n x) = F.coefficient u n * z^n := by
    rw [coefficient, show (fun x => F.addend u z n x) =
      (fun x => z^n / n.factorial * (F.term n x • u x)) from rfl, integral_const_mul]
    ring
  simp_rw [e] at m
  exact m

omit [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)] in
theorem at_real (u : X → ℂ) (t : ℝ) : F.curve u t = ∫ x, F.mix t x • u x := by
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have q := ((F.series t x).smul_const (u x)).tsum_eq
  simpa only [addend, smul_assoc, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_natCast] using q

end
end Theory.SmoothMixture.Family
