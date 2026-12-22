import math.GasLaw
import math.CountLimits

/-!
# Extensive growth of the occupied cell's log volume
-/
namespace Theory.TestGas
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology
noncomputable section

open CountCells
open scoped Classical

abbrev Sample := ℕ → Phase

abbrev ambient : Measure Sample := iid liouville

def advance (t : ℝ) (x : Sample) : Sample := fun i => flow t (x i)

theorem microscopic_invariance (t : ℝ) : MeasurePreserving (advance t) ambient ambient := by
  refine ⟨measurable_pi_lambda _ (fun i => (measurable_flow t).comp (measurable_pi_apply i)), ?_⟩
  exact (Measure.infinitePi_map_pi (fun _ : ℕ => liouville)
    (f := fun _ => flow t) (fun _ => measurable_flow t)).trans (by simp only [(invariant t).map_eq])

end
end Theory.TestGas
