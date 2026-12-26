import math.CaptureReadings

/-!
# A closed loading protocol and the capture bound

Average a perfect readout over equally likely inputs. An output
independent of the message with one fixed final value has zero Shannon
entropy. Conservation of the sum of the exterior record entropy and
transferred entropy then determines the net transfer. Compare the
enclosing shell with the final Schwarzschild sphere using the mass
budget, before applying the separate heat test.
-/
namespace Theory
noncomputable section
open Real Set AreaCapacity Shannon

namespace ShellReadings

def average {W : ℕ} (P : Fin W → Fin W → ℝ) (j : Fin W) :=
  ∑ i, 1 / (W : ℝ) * P i j

theorem erased {W : ℕ} (hW : 0 < W) (Q : Fin W → Fin W → ℝ) (k : Fin W)
    (reset : ∀ i j, Q i j = if j = k then 1 else 0) :
    shannon 1 (average Q) = 0 := by
  have hw : (W : ℝ) ≠ 0 := by positivity
  have point (j : Fin W) : average Q j = if j = k then 1 else 0 := by
    by_cases h : j = k <;> simp [average,reset,h,hw]
  unfold shannon
  have zero (j : Fin W) : average Q j * log (average Q j) = 0 := by
    rw [point]
    split <;> simp
  simp [zero]

/-- Perfect readout and deterministic erasure leave no independent
choice of entropy cost for a uniform finite message. -/
theorem accounting_iff {W : ℕ} (hW : 0 < W) {M : ℝ} (p : Transfer M) :
    (∃ (P Q : Fin W → Fin W → ℝ) (k : Fin W),
      (∀ i, P i i = 1) ∧ (∀ i j, i ≠ j → P i j = 0) ∧
      (∀ i j, Q i j = if j = k then 1 else 0) ∧
      p.entropy 0 + shannon 1 (average P) = p.entropy M + shannon 1 (average Q)) ↔
      p.net = log W := by
  constructor
  · rintro ⟨P,Q,k,hit,miss,reset,account⟩
    have h : shannon 1 (average P) = recordEntropy W := perfect_readout hW P hit miss
    rw [h,record_entropy hW,erased hW Q k reset] at account
    unfold Transfer.net
    linarith
  · intro h
    let k : Fin W := ⟨0,hW⟩
    let P : Fin W → Fin W → ℝ := fun i j => if i = j then 1 else 0
    let Q : Fin W → Fin W → ℝ := fun _ j => if j = k then 1 else 0
    have hit (i) : P i i = 1 := by simp [P]
    have miss (i j) (hij : i ≠ j) : P i j = 0 := ite_eq_right hij
    have reset (i j) : Q i j = if j = k then 1 else 0 := rfl
    refine ⟨P,Q,k,hit,miss,reset,?_⟩
    have he : shannon 1 (average P) = recordEntropy W := perfect_readout hW P hit miss
    rw [he,record_entropy hW,erased hW Q k reset]
    unfold Transfer.net at h
    linarith

end ShellReadings
open ShellReadings

namespace ShellReadings
variable {G ℏ A : ℝ} {R : Region}

theorem fits (hG : 0 < G) {r m : ℝ} (hm : 0 ≤ m)
    (outside : 2 * G * m ≤ r) (budget : 4 * π * r^2 ≤ A) :
    Scales.area G 1 m ≤ A := by
  rw [Scales.area_eq_sphere,one_pow,div_one]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) outside 2)
    (by positivity : 0 ≤ 4 * π)).trans budget


theorem fits_iff (hG : 0 < G) {m : ℝ} (hm : 0 ≤ m) :
    (∃ r : ℝ, 2 * G * m ≤ r ∧ 4 * π * r^2 ≤ A) ↔ Scales.area G 1 m ≤ A := by
  constructor
  · rintro ⟨r,lo,hi⟩
    exact fits hG hm lo hi
  · intro h
    rw [Scales.area_eq_sphere,one_pow,div_one] at h
    exact ⟨_,le_rfl,h⟩

end ShellReadings
end
end Theory
