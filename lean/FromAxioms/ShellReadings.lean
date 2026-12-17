import FromAxioms.CaptureReadings

/-!
# A closed loading protocol and the capture bound

Average a perfect readout over equally likely inputs. An output
independent of the message with one fixed final value has zero Shannon
entropy. Conservation of the sum of the exterior record entropy and
transferred entropy then determines the net transfer. Compare the
enclosing shell with the final Schwarzschild sphere using the mass
budget, before applying the separate heat test.
-/
namespace FromAxioms
noncomputable section
open Real Set SourceNode AreaCapacity Shannon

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

end ShellReadings
open ShellReadings

/-- One available loading experiment per readable code. The radius,
mass and exterior odds are measured independently of the heat test. -/
def SourceNode.A19.closedCapture (R : Region) (G A : ℝ) : Prop :=
  ∀ W, R.reads W → 0 < W →
    ∃ (P Q : Fin W → Fin W → ℝ) (k : Fin W),
      (∀ i, P i i = 1) ∧ (∀ i j, i ≠ j → P i j = 0) ∧
      (∀ i j, Q i j = if j = k then 1 else 0) ∧
      ∃ r m : ℝ, 0 ≤ m ∧ 2 * G * m ≤ r ∧ 4 * π * r^2 ≤ A ∧
      ∃ (M : ℝ) (p : Transfer M), R.available M p ∧ M = m ∧
        p.entropy 0 + shannon 1 (average P) = p.entropy M + shannon 1 (average Q)

namespace ShellReadings
variable {G ℏ A : ℝ} {R : Region}

theorem fits (hG : 0 < G) {r m : ℝ} (hm : 0 ≤ m)
    (outside : 2 * G * m ≤ r) (budget : 4 * π * r^2 ≤ A) :
    Scales.area G 1 m ≤ A := by
  rw [Scales.area_eq_sphere,one_pow,div_one]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) outside 2)
    (by positivity : 0 ≤ 4 * π)).trans budget

theorem fixed_area_capture (hG : 0 < G) (lab : A19.closedCapture R G A) :
    Capturable R G A := by
  intro W read hW
  obtain ⟨P,Q,k,hit,miss,reset,r,m,hm,outside,budget,M,p,available,e,account⟩ :=
    lab W read hW
  have initial : shannon 1 (average P) = recordEntropy W := perfect_readout hW P hit miss
  rw [initial,erased hW Q k reset] at account
  refine ⟨M,p,available,e.symm ▸ hm,?_,?_⟩
  · rw [e]
    exact fits hG hm outside budget
  · unfold Transfer.net
    linarith

theorem capacity (hG : 0 < G) (hh : 0 < ℏ) (lab : A19.closedCapture R G A)
    (test : A19.captureTest R G ℏ) :
    ∃ N : ℕ, IsGreatest {W | R.reads W} N ∧ (N : ℝ) ≤ exp (A / (4 * (G * ℏ))) :=
  CaptureReadings.capacity hG hh (fixed_area_capture hG lab) test

end ShellReadings
end
end FromAxioms
