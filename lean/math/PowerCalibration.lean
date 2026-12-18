import math.StaticBounds

/-!
# Calibrating a family of power laws

The decay exponent and scale of a nonzero asymptotic signal are
identifiable from a single input of positive weight. A family admits
one common scale precisely when all its positive-weight signals agree
after division by their weights.
-/
namespace Theory.PowerTails
open Filter Topology

theorem scaled_iff {f : ℝ → ℝ} {k : ℕ} {a : ℝ} (ha : a ≠ 0)
    (h : Tendsto (fun r : ℝ => r ^ k * f r) atTop (𝓝 a))
    {j : ℕ} {b : ℝ} (hb : b ≠ 0) :
    Tendsto (fun r : ℝ => r ^ j * f r) atTop (𝓝 b) ↔ j = k ∧ b = a :=
  ⟨fun q => unique hb ha q h, by rintro ⟨rfl,rfl⟩; exact h⟩

theorem constant_times (k : ℕ) (a : ℝ) :
    Tendsto (fun r : ℝ => r ^ k * (a * r⁻¹ ^ k)) atTop (𝓝 a) := by
  simpa only [mul_one,mul_left_comm a] using (inverse_power k).const_mul a

variable {S : Type*} (weight : S → ℝ) (signal : S → ℝ → ℝ)

/-- Common leading coefficient, tested only on inputs of positive weight. -/
def Calibrated (k : ℕ) (c : ℝ) : Prop :=
  ∀ s, 0 < weight s → Tendsto (fun r : ℝ => r^k * signal s r) atTop (𝓝 (c * weight s))

theorem calibrated_iff {k : ℕ} {c : ℝ} :
    Calibrated weight signal k c ↔
    ∀ s, 0 < weight s → Tendsto (fun r : ℝ => r^k * signal s r / weight s) atTop (𝓝 c) := by
  constructor
  · intro h s hs
    simpa [hs.ne'] using (h s hs).div_const (weight s)
  · intro h s hs
    simpa [hs.ne'] using (h s hs).mul_const (weight s)

theorem calibration_unique {s : S} (hs : 0 < weight s)
    {i j : ℕ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (p : Calibrated weight signal i a) (q : Calibrated weight signal j b) :
    i = j ∧ a = b := by
  obtain ⟨eq,e⟩ := unique (mul_ne_zero ha hs.ne') (mul_ne_zero hb hs.ne') (p s hs) (q s hs)
  exact ⟨eq,mul_right_cancel₀ hs.ne' e⟩

end Theory.PowerTails

namespace Theory.StaticExperiments
open PowerTails
noncomputable section

theorem power_calibration (k j : ℕ) :
    (∃ b : ℝ, 0 < b ∧ Calibrated (fun _ => 1) (inversePower k).bare j b) ↔ j = k := by
  constructor
  · rintro ⟨b,hb,law⟩
    have h := law () one_pos
    rw [mul_one] at h
    exact (scaled_iff (f := fun r => r⁻¹ ^ k) one_ne_zero (inverse_power k) hb.ne').mp h |>.1
  · rintro rfl
    refine ⟨1,one_pos,fun _ _ => ?_⟩
    rw [mul_one]
    exact inverse_power _

end
end Theory.StaticExperiments

namespace Theory.StaticExperiments
noncomputable section

/-- A power law of arbitrary strength with transparent screens. -/
def scaledPower (k : ℕ) (a : ℝ) : StaticTest Unit Unit :=
  response (fun r => a * r⁻¹ ^ k) (fun r => a * r⁻¹ ^ k)

end
end Theory.StaticExperiments
