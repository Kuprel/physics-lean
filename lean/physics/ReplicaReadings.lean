import physics.ExperimentalConditions

namespace Theory.ReplicaReadings
noncomputable section
open Filter Topology Real Set ExperimentalConditions Shannon EntropyReadings

variable {N : ℕ} {u : Fin (N+1) → ℝ} {G ℏ : ℝ} {bulk curve : ℝ → ℝ} {lengths : Set ℝ}

theorem least (h : ReplicaExperiment u G ℏ bulk curve lengths) : IsLeast lengths (curve 1) :=
  least_iff.mpr ⟨h.member,h.compare⟩

theorem defect (h : ReplicaExperiment u G ℏ bulk curve lengths) :
    action (probabilities u) =ᶠ[𝓝 1] fun n => bulk n + (n-1) * curve n / (4*G*ℏ) :=
  angle_defect h.seam

theorem stationary (h : ReplicaExperiment u G ℏ bulk curve lengths) :
    HasDerivAt bulk 0 1 :=
  stationary_of_reversal
    (EntropyVariations.bulk_derivative (of_scores u) h.continuous (defect h)) h.reversal

theorem ryu_takayanagi (h : ReplicaExperiment u G ℏ bulk curve lengths) :
    shannon 1 (probabilities u) = sInf lengths / (4*G*ℏ) :=
  (length_law (probabilities_pos u) (probabilities_total u (Nat.succ_pos _))
    h.seam h.reversal h.continuous (least h)).2

theorem interval {L ℓ ε : ℝ} (h : ReplicaExperiment u G 1 bulk curve lengths)
    (arc : IsLeast lengths (Holography.surfaceLength L ℓ ε)) :
    PhysicalInputs.IntervalRule (shannon 1 (probabilities u)) L G ℓ ε := by
  simpa [PhysicalInputs.IntervalRule,arc.csInf_eq] using ryu_takayanagi h
end
end Theory.ReplicaReadings
