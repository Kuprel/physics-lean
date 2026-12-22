import math.SignalTube
import math.SchwingerBoxes

/-!
# Nonzero real time connected four point function

The Euclidean witness has compact, strictly ordered supports.
Translate it far enough into positive time. If real time satisfied
Wick factorization, the connected moment would vanish on every slice
of these supports, hence on the witness itself.
-/
namespace Theory.SignalWitness
open Filter Topology Complex

open BulkDistribution (Test Plane)

open SectionDecay (Times Tests Profiles q)
open TimeGaps (positions)
open SharpAnalytic (tube)
open FiniteTube (axis)
noncomputable section

theorem chamber {s : Times 4} (a : 0 < s 0) (p : StrictMono s) : axis s ∈ tube 4 := by
  intro i
  change (TimeGaps.gaps 0 (axis s) i).im < 0
  cases i using Fin.cases with
  | zero =>
    rw [TimeGaps.zero_gap,sub_zero]
    simpa [axis] using a
  | succ j =>
    rw [TimeGaps.next_gap,sub_im]
    have e := p j.castSucc_lt_succ
    simp [axis]
    linarith

end
end Theory.SignalWitness
