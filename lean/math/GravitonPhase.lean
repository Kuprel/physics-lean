import math.GravitonBox
import math.GravitonTrace

/-!
# Soft-subtracted two-particle cut of the all-plus amplitude

The kinematic input is the product of the all-plus one-loop amplitude
and the Einstein tree with two negative helicities. Strip off the
coupling and the common external spinor phase. x is the cut polar
cosine. The axis is chosen opposite the fourth leg.
-/
namespace Theory.GravityPhase
noncomputable section
open Real MeasureTheory Set

/-- Cancellation of the doubled propagators after GravitonTrace.numerator. -/
theorem cancel {s a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hs : s+a+b = 0) (F : ℝ) :
    s * F * (a*b*s^2) / (a^2*b^2) = -s^2 * F * (1/a + 1/b) := by
  field_simp
  linear_combination s^2*F * hs

def incident (s z : ℝ) := s/2*(1-z)
def crossed (s z : ℝ) := s/2*(1+z)
def invariant (s z : ℝ) := s^2 + incident s z ^ 2 + crossed s z ^ 2

theorem loop (s z : ℝ) :
    GravitonBox.polynomial s (-incident s z) +
    GravitonBox.polynomial (-incident s z) (-crossed s z) +
    GravitonBox.polynomial (-crossed s z) s = -invariant s z / 240 := by
  rw [GravitonBox.all_plus (by unfold incident crossed; ring),invariant,neg_sq,neg_sq]

def cosine (a b x φ : ℝ) := a*x+b*√(1-x^2)*cos φ

/-- Subtract the value for a soft exchanged graviton in this channel. -/
def sub (s a b x φ : ℝ) :=
  (invariant s (cosine a b x φ) - invariant s a)/(s * (-incident s x))

theorem soft (s a b φ : ℝ) : invariant s (cosine a b 1 φ) = invariant s a := by
  simp [cosine]

theorem ratio {s : ℝ} (hs : s ≠ 0) (a b x φ : ℝ) :
    sub s a b x φ = (a^2 - cosine a b x φ ^ 2)/(1-x) := by
  by_cases h : 1-x = 0
  · simp [sub,incident,h]
  unfold sub invariant incident crossed
  field_simp
  ring

def mean (f : ℝ → ℝ) := (∫ φ in (0:ℝ)..2*π, f φ)/(2*π)

theorem average (a b : ℝ) : mean (fun φ => (a+b*cos φ)^2) = a^2+b^2/2 := by
  have e (φ : ℝ) : (a+b*cos φ)^2 = a^2 + (2*a*b*cos φ + b^2*cos φ ^2) := by ring
  rw [mean,funext e,intervalIntegral.integral_add intervalIntegrable_const
    ((show Continuous (fun φ => 2*a*b*cos φ+b^2*cos φ ^2) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_add (f := fun φ => 2*a*b*cos φ) (g := fun φ => b^2*cos φ ^2)
      (by exact (show Continuous (fun φ => 2*a*b*cos φ) by fun_prop).intervalIntegrable _ _)
      (by exact (show Continuous (fun φ => b^2*cos φ ^2) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_cos,
    integral_cos_sq,intervalIntegral.integral_const,sin_two_pi,sin_zero,smul_eq_mul]
  field_simp
  ring

theorem azimuth {s : ℝ} (hs : s ≠ 0) (a b : ℝ) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1)
    (hn : x ≠ 1) : mean (sub s a b x) = (a^2-b^2/2)*(1+x) := by
  have h : Continuous (fun φ => cosine a b x φ ^ 2) := by unfold cosine; fun_prop
  rw [funext (ratio hs a b x),mean,intervalIntegral.integral_div,
    intervalIntegral.integral_sub intervalIntegrable_const (h.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul]
  have e := average (a*x) (b*√(1-x^2))
  rw [mean,div_eq_iff (by positivity),mul_pow b,sq_sqrt
    (show 0 ≤ 1-x^2 by nlinarith [hx.1,hx.2])] at e
  unfold cosine
  rw [e]
  have := sub_ne_zero.mpr (Ne.symm hn)
  field_simp
  ring

/-- Identical-particle symmetry factor included. -/
def phase (s a b : ℝ) := 1/2 * (1/(8*π)) *
  ((∫ x in (-1:ℝ)..1, mean (sub s a b x))/2)

theorem phase_eval {s : ℝ} (hs : s ≠ 0) (a b : ℝ) :
    phase s a b = (a^2-b^2/2)/(16*π) := by
  have e : (∫ x in (-1:ℝ)..1, mean (sub s a b x)) =
      ∫ x in (-1:ℝ)..1, (a^2-b^2/2)*(1+x) := by
    apply intervalIntegral.integral_congr_ae
    have hn : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff]
    filter_upwards [hn] with x hx h
    rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at h
    exact azimuth hs a b ⟨h.1.le,h.2⟩ hx
  rw [phase,e,intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (g := fun x => x) intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,integral_id]
  ring

def channel (s a b : ℝ) := s^3 * (phase s a b + phase s (-a) b) * (8*π)

theorem invariant_form {s a b : ℝ} (hs : s ≠ 0) (hab : a^2+b^2 = 1) :
    channel s a b = s*(s^2-6*(-incident s a)*(-crossed s a)) := by
  rw [channel,phase_eval hs,phase_eval hs,incident,crossed]
  rw [show b^2 = 1-a^2 by linarith]
  field_simp
  ring

end
end Theory.GravityPhase
