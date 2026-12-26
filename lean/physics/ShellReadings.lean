import math.ShellReadings
import physics.CaptureReadings
import physics.ExperimentalConditions

namespace Theory
noncomputable section
open Real Set ExperimentalConditions AreaCapacity Shannon

open ShellReadings

namespace ShellReadings
variable {G ℏ A : ℝ} {R : Region}

theorem fixed_area_capture (lab : ShellExperiment R G A) :
    Capturable R G A := by
  intro W read hW
  obtain ⟨M,p,available,shell,account⟩ := lab W read hW
  exact ⟨M,p,available,M.val_nonneg,shell,
    (record_entropy hW).trans (show p.net = log W from account).symm |>.le⟩

/-- Recover a perfect reader, a reset output and an exact entropy
balance from the reduced loading condition. -/
theorem readout (lab : ShellExperiment R G A) {W : ℕ} (read : R.reads W) (hW : 0 < W) :
    ∃ (M : ℝ) (p : Transfer M), R.available M p ∧
      ∃ (P Q : Fin W → Fin W → ℝ) (k : Fin W),
        (∀ i, P i i = 1) ∧ (∀ i j, i ≠ j → P i j = 0) ∧
        (∀ i j, Q i j = if j = k then 1 else 0) ∧
        p.entropy 0 + shannon 1 (average P) = p.entropy M + shannon 1 (average Q) := by
  obtain ⟨M,p,available,_,account⟩ := lab W read hW
  exact ⟨M,p,available,(accounting_iff hW p).mpr account⟩

theorem capacity (hG : 0 < G) (hh : 0 < ℏ) (lab : ShellExperiment R G A)
    (test : CaptureExperiment R G ℏ) :
    ∃ N : ℕ, IsGreatest {W | R.reads W} N ∧ (N : ℝ) ≤ exp (A / (4 * (G * ℏ))) :=
  CaptureReadings.capacity hG hh (fixed_area_capture lab) test
end ShellReadings
end
end Theory
