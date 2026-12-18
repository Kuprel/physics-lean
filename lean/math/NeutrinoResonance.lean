import math.NeutrinoForward
import math.NeutrinoMedium

/-!
# Constant-density electron-neutrino resonance

Add the charged-current potential to the electron diagonal.
A uniform neutral contribution c is included on both diagonals.
Resonance means maximal mixing, characterized by full conversion
at some nonnegative baseline. In the uncoupled case the probability
is identically zero, including at a level crossing.
-/
namespace Theory.Neutrino
open Matrix YukawaSpectrum
open Real (sin cos)
noncomputable section

def matter (θ : ℝ) (m : Fin 2 → ℝ) (E G n c : ℝ) : Mat 2 :=
  vacuum (rotation θ) m E + diagonal ![((c + potential G n : ℝ):ℂ),(c:ℂ)]

def detuning (θ : ℝ) (m : Fin 2 → ℝ) (E G n : ℝ) :=
  split m * cos (2*θ) / (4*E) - potential G n/2

def coupling (θ : ℝ) (m : Fin 2 → ℝ) (E : ℝ) :=
  split m * sin (2*θ) / (4*E)

def center (m : Fin 2 → ℝ) (E G n c : ℝ) :=
  (m 0 ^ 2 + m 1 ^ 2)/(4*E) + potential G n/2 + c

theorem reduce (θ : ℝ) (m : Fin 2 → ℝ) (E G n c : ℝ) :
    matter θ m E G n c =
      block (center m E G n c) (detuning θ m E G n) (coupling θ m E) := by
  rw [matter,vacuum,linear_combination_form]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block,center,detuning,coupling,split] <;> ring

theorem density_probability (θ : ℝ) (m : Fin 2 → ℝ) (E G n c L : ℝ) :
    let d := detuning θ m E G n
    let b := coupling θ m E
    prob (matter θ m E G n c) L 0 1 = b^2/(d^2+b^2) * sin (gap d b * L)^2 := by
  dsimp only
  rw [reduce,matter_probability,depth]

theorem uncoupled {θ : ℝ} {m : Fin 2 → ℝ} (h : split m * sin (2*θ) = 0)
    (E G n c L : ℝ) : prob (matter θ m E G n c) L 0 1 = 0 := by
  rw [density_probability]
  simp [coupling,h]

theorem peak (a d b : ℝ) :
    (∃ L : ℝ, 0 ≤ L ∧ prob (block a d b) L 0 1 = 1) ↔ d = 0 ∧ b ≠ 0 := by
  have h := maximum a d b
  rw [← depth_eq]
  constructor
  · rintro ⟨L,hL,e⟩
    have low : 1 ≤ depth d b := h.2 ⟨L,hL,e⟩
    refine le_antisymm ?_ low
    by_cases hb : b = 0
    · simp [depth,hb]
    · rw [depth,div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg d]
  · intro e
    rw [e] at h
    exact h.1

theorem resonance {E : ℝ} (he : 0 < E) (θ : ℝ) (m : Fin 2 → ℝ) (G n c : ℝ) :
    (∃ L : ℝ, 0 ≤ L ∧ prob (matter θ m E G n c) L 0 1 = 1) ↔
      2 * Real.sqrt 2 * G * n * E = split m * cos (2*θ) ∧ split m * sin (2*θ) ≠ 0 := by
  rw [reduce,peak,detuning,coupling,sub_eq_zero,div_eq_iff (by positivity : 4*E ≠ 0),
    div_ne_zero_iff,and_iff_left (by positivity : 4*E ≠ 0),eq_comm]
  rw [show potential G n / 2 * (4*E) = 2 * Real.sqrt 2 * G * n * E by
    unfold potential; ring]

theorem msw {E : ℝ} (he : 0 < E) {θ : ℝ} {m : Fin 2 → ℝ}
    (hm : split m * sin (2*θ) ≠ 0) (G n c : ℝ) :
    (∃ L : ℝ, 0 ≤ L ∧ prob (matter θ m E G n c) L 0 1 = 1) ↔
      2 * Real.sqrt 2 * G * n * E = split m * cos (2*θ) := by
  rw [resonance he,and_iff_left hm]

end
end Theory.Neutrino
