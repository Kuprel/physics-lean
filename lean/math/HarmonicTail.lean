import Mathlib
import math.Irreducible

/-!
# A sign constraint on harmonic tail certificates

In a rotational average, a sign autocorrelation is ∑ eₙ Pₙ(t). The pointwise
inequality below implies ∑ eₙ (1 − 2Pₙ(t) + Pₙ(2t²−1)) ≥ 0. The weighted
estimate uses this extra inequality before removing the known projection
energies. The Legendre recurrence is evaluated on a fixed rational grid.
-/
namespace Theory.HarmonicTail
open MeasureTheory
noncomputable section

theorem sign_step {a b c : ℝ} (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) :
    0 ≤ 1 - a*b - b*c + a*c := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> norm_num

theorem chain {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a b c : Ω → ℝ} (ha : ∀ x, a x = 1 ∨ a x = -1) (hb : ∀ x, b x = 1 ∨ b x = -1)
    (hc : ∀ x, c x = 1 ∨ c x = -1)
    (hab : Integrable (fun x => a x * b x) μ) (hbc : Integrable (fun x => b x * c x) μ)
    (hac : Integrable (fun x => a x * c x) μ)
    {E P Q : ℕ → ℝ} (mass : HasSum E 1)
    (step : HasSum (fun n => E n * P n) (∫ x, a x * b x ∂μ))
    (same : (∫ x, b x * c x ∂μ) = ∫ x, a x * b x ∂μ)
    (twice : HasSum (fun n => E n * Q n) (∫ x, a x * c x ∂μ)) :
    ∃ d : ℝ, 0 ≤ d ∧ HasSum (fun n => E n * (1 - 2*P n + Q n)) d := by
  have pos : 0 ≤ ∫ x, 1 - a x * b x - b x * c x + a x * c x ∂μ :=
    integral_nonneg fun x => sign_step (ha x) (hb x) (hc x)
  have hi : Integrable (fun x => 1 - a x * b x) μ := (integrable_const (1:ℝ)).sub hab
  have hj : Integrable (fun x => 1 - a x * b x - b x * c x) μ := hi.sub hbc
  rw [integral_add hj hac,integral_sub hi hbc,integral_sub (integrable_const (1:ℝ)) hab,
    integral_const,probReal_univ,one_smul,same] at pos
  refine ⟨_,pos,?_⟩
  convert ((mass.sub step).sub step).add twice using 1
  all_goals first | rfl | (funext n; ring)

/-- C is the cost charged to each degree, H the additional sign constraint.
Known lower bounds B may vanish except at finitely many degrees. -/
theorem charge {E B C H : ℕ → ℝ} {d m r t u : ℝ} (mass : HasSum E 1)
    (chainSum : HasSum (fun n => E n * H n) d) (hd : 0 ≤ d)
    (hm : HasSum B m) (hb : ∀ n, B n ≤ E n)
    (hs : HasSum (fun n => B n * H n) r)
    (hc : HasSum (fun n => (E n - B n) * C n) t)
    {w : ℝ} (hw : 0 ≤ w) (ceiling : ∀ n, C n + w*H n ≤ u) :
    t ≤ (1-m)*u + w*r := by
  have h := hasSum_le (fun n => show
      (E n - B n) * C n + w * (E n * H n - B n * H n) ≤ (E n - B n) * u by
      rw [← sub_mul, mul_left_comm w,← mul_add]
      exact mul_le_mul_of_nonneg_left (ceiling n) (sub_nonneg.mpr (hb n)))
    (hc.add ((chainSum.sub hs).mul_left w)) ((mass.sub hm).mul_right u)
  nlinarith

def energy (t x y : ℝ) := (1 - t^2) * y^2 + (x - t*y)^2

theorem energy_swap (t x y : ℝ) : energy t x y = energy t y x := by
  unfold energy
  ring

/-- A Legendre step is nonexpansive in the quadratic energy, even at ±1. -/
theorem propagation (n : ℕ) (t x y z : ℝ)
    (hz : (n+1:ℝ) * z = (2*n+1:ℝ)*t*y - n*x) :
    energy t y z ≤ energy t x y := by
  rw [energy_swap t y z]
  have eq : (n+1:ℝ) * (z - t*y) = -n * (x - t*y) := by linarith
  have ht : (n+1:ℝ)^2*(z-t*y)^2 = (n:ℝ)^2*(x-t*y)^2 := by
    rw [← mul_pow,eq,mul_pow,neg_sq]
  unfold energy
  apply add_le_add_right
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n+1:ℝ)^2)
  rw [ht]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

theorem step_bound {t x y δ : ℝ} (ht : |t| ≤ 1) (he : energy t x y ≤ δ^2)
    (hδ : 0 ≤ δ) : |y| ≤ |x| + δ := by
  rw [energy_swap] at he
  have hsq : (y - t*x)^2 ≤ δ^2 :=
    (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr (by
      nlinarith [sq_abs t, abs_nonneg t] : t^2 ≤ 1)) (sq_nonneg x))).trans he
  calc
    |y| = |t*x + (y-t*x)| := by ring_nf
    _ ≤ |t*x| + |y-t*x| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul]
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg x) ht)
        ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg hδ))

end
end Theory.HarmonicTail
