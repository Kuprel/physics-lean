import math.BMNModesQuantize

/-!
# An explicit pair scattering amplitude for unequal as well as equal modes
-/
namespace Theory.PlaneWave.Modes
noncomputable section
set_option autoImplicit false

open Real

def polynomial (g i j A B : ℝ) :=
  1 - 4*g*i*j - (A*B + g*i*j)^2 - g*(A*j+i*B)^2

theorem channel_value (g : ℝ) (i j : ℤ) :
    channel g i j =
      scalePair g i j ^ 2/8 * polynomial g i j (omega g i) (omega g j) := by
  have a : scalePair g (-i) (-j) = scalePair g i j := by simp [scalePair]
  simp only [channel,coupling,cross,block,omega_flip,Int.cast_neg,a,polynomial]
  ring

theorem add_channels {g : ℝ} (hg : 0 ≤ g) (i j : ℤ) :
    channel g i j + channel g i (-j) =
      -(g*((i:ℝ)^2+j^2+2*g*i^2*j^2))/(2*omega g i*omega g j) := by
  have a : scalePair g i (-j) = scalePair g i j := by simp [scalePair]
  rw [channel_value,channel_value,a,omega_flip,Int.cast_neg,scalePair_sq hg,
    ← mul_add]
  have e : polynomial g i j (omega g i) (omega g j) +
      polynomial g i (-j) (omega g i) (omega g j) =
        -4*g*((i:ℝ)^2+j^2+2*g*i^2*j^2) := by
    unfold polynomial
    ring_nf
    simp only [omega_sq hg]
    ring
  rw [e]
  ring

theorem amplitude_formula {g : ℝ} (hg : 0 ≤ g) (m n : ℕ) :
    transition g m n =
      -2*g*((m:ℝ)^2+n^2+2*g*m^2*n^2)/(frequency g m*frequency g n*size m*size n) := by
  rw [transition,add_channels hg,omega_nat,omega_nat]
  push_cast
  ring

theorem transition_symm {g : ℝ} (hg : 0 ≤ g) (m n : ℕ) :
    transition g m n = transition g n m := by
  rw [amplitude_formula hg,amplitude_formula hg]
  ring

theorem transition_diag {g : ℝ} (hg : 0 ≤ g) (n : ℕ) :
    transition g n n = -2*(g*(n:ℝ)^2) := by
  rw [amplitude_formula hg,mul_assoc (frequency g n*frequency g n),← sq (frequency g n),
    ← sq (size n),size_sq,square_frequency hg]
  by_cases h : n = 0
  · simp [h]
  rw [multiplicity,ite_eq_right h]
  field_simp
  ring

theorem off_diagonal {g : ℝ} (hg : 0 < g) {m n : ℕ} (h : m ≠ n) :
    transition g m n < 0 := by
  rw [amplitude_formula hg.le]
  have u := size_pos m
  have v := size_pos n
  have a := frequency_pos hg.le m
  have b := frequency_pos hg.le n
  have p : 0 < (m:ℝ)^2+n^2+2*g*m^2*n^2 := by
    rcases (show 0 < m ∨ 0 < n by omega) with h|h <;> positivity
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) p) (by positivity)

end
end Theory.PlaneWave.Modes
