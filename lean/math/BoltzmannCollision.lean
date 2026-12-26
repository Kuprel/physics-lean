import Mathlib
import math.Irreducible

/-!
# Binary collisions in a classical relativistic dilute gas

P labels momenta on the mass shell. The measure on collision channels
counts each reversible pair of incoming and outgoing states together,
absorbing phase space, rates and the symmetry factor. The two molecular
chaos products use the same positive measure. This is the weak form of
a local elastic Boltzmann operator, with no quantum occupancy factors.
-/
namespace Theory.BoltzmannCollision
noncomputable section
open MeasureTheory Real

abbrev Four := Fin 4 → ℝ
abbrev Channel (P : Type*) := (P × P) × (P × P)

variable {P : Type*} [MeasurableSpace P]

def pair (f : P → ℝ) (a : P × P) := f a.1 * f a.2

/-- Weak gain minus loss for one reversible channel. -/
def transfer (f φ : P → ℝ) (a : Channel P) :=
  (pair f a.1 - pair f a.2) * ((φ a.2.1 + φ a.2.2) - (φ a.1.1 + φ a.1.2))

def collision (ν : Measure (Channel P)) (f φ : P → ℝ) :=
  ∫ a, transfer f φ a ∂ν

def elastic (p : P → Four) (ν : Measure (Channel P)) : Prop :=
  ∀ᵐ a ∂ν, p a.1.1 + p a.1.2 = p a.2.1 + p a.2.2

theorem number (ν : Measure (Channel P)) (f : P → ℝ) :
    collision ν f (fun _ => 1) = 0 := by simp [collision, transfer]

theorem momentum {p : P → Four} {ν : Measure (Channel P)} (h : elastic p ν)
    (f : P → ℝ) (i : Fin 4) : collision ν f (fun q => p q i) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [h] with a ha
  have he := congrFun ha i
  simp only [Pi.add_apply] at he
  simp [transfer, he]

/-- The production integrand, symmetric under reversal of the collision. -/
def production (f : P → ℝ) (a : Channel P) :=
  (pair f a.1 - pair f a.2) * (log (pair f a.1) - log (pair f a.2))

omit [MeasurableSpace P] in
theorem log_test {f : P → ℝ} (hf : ∀ x, 0 < f x) :
    transfer f (fun q => -log (f q)) = production f := by
  funext a
  rw [transfer, production, pair, pair, log_mul (hf _).ne' (hf _).ne',
    log_mul (hf _).ne' (hf _).ne']
  ring

omit [MeasurableSpace P] in
theorem dissipation {f : P → ℝ} (hf : ∀ x, 0 < f x) (a : Channel P) :
    0 ≤ production f a ∧ (production f a = 0 ↔ pair f a.1 = pair f a.2) := by
  have hp (z : P × P) : 0 < pair f z := mul_pos (hf _) (hf _)
  unfold production
  rcases lt_trichotomy (pair f a.1) (pair f a.2) with h | h | h
  · have hl := Real.strictMonoOn_log (hp _) (hp _) h
    have ht := mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr hl)
    exact ⟨ht.le, iff_of_false ht.ne' h.ne⟩
  · simp [h]
  · have hl := Real.strictMonoOn_log (hp _) (hp _) h
    have ht := mul_pos (sub_pos.mpr h) (sub_pos.mpr hl)
    exact ⟨ht.le, iff_of_false ht.ne' h.ne'⟩

theorem equilibrium {f : P → ℝ} {ν : Measure (Channel P)} (hf : ∀ x, 0 < f x)
    (hi : Integrable (production f) ν) :
    (∫ a, production f a ∂ν) = 0 ↔ ∀ᵐ a ∂ν, pair f a.1 = pair f a.2 := by
  rw [integral_eq_zero_iff_of_nonneg_ae (ae_of_all ν fun a => (dissipation hf a).1) hi]
  exact Filter.eventually_congr (ae_of_all ν fun a => (dissipation hf a).2)

end
end Theory.BoltzmannCollision
