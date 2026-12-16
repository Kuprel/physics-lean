import FromAxioms.InvisibleMixing

/-!
# Inclusive neutral decay in the zero-width limit

Take the detector-window limit after summing every accessible pair.
The detector resolution is common to all modes. Unitary mixing drops
out of the inclusive answer even before taking the limit.
-/
namespace FromAxioms.InclusiveDecay
noncomputable section
open Matrix Filter Topology InvisibleMixing NeutralDecay

variable {n : ℕ} (s : Finset (Fin n)) (U : Mix n) (unitary : Uᴴ * U = 1)
  (M c : ℝ)

def inclusive (ε : ℝ) := ∑ i, ∑ j,
  Complex.normSq ((Uᴴ * project s * U) i j) * window M c ε

include unitary in
theorem at_resolution (ε : ℝ) : inclusive s U M c ε = s.card * window M c ε := by
  rw [← count s,← invariant U _ unitary,sumSq,Finset.sum_mul]
  simp only [Finset.sum_mul,inclusive]

include unitary in
theorem total_width (positive : 0 < M) :
    Tendsto (inclusive s U M c) (𝓝[>] (0:ℝ)) (𝓝 (s.card * (M*c^2/(24*Real.pi)))) := by
  simp only [funext (at_resolution s U unitary M c)]
  exact (rate positive c).const_mul _

end
end FromAxioms.InclusiveDecay
