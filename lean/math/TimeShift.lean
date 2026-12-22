import math.TimeVariation
import math.TimeGram
import math.WightmanDomain

/-!
# Real translations of field words

External time translation acts by the actual unitary group of the
transfer Hamiltonian. This holds in norm for every spacetime test
without any support restrictions.
-/
namespace Theory.TimeShift
open Filter Topology MeasureTheory Function Complex
open TimeGaps (positions Points sequence)
open SectionDecay (Profiles Times Tests q)
open SharpAnalytic (tube)

open SliceRun (Row)
open SlicePath (path Origin)
open BulkDistribution (Test)
open SchwartzMoves (move)
open scoped InnerProductSpace
noncomputable section
variable {k : ℕ} {t : ℝ}

theorem sequence_add (z : Points k) (g : Profiles k) (a : ℂ) :
    sequence (fun i => z i+a) g = SlicePath.move a (sequence z g) := by
  simp only [TimeGaps.sequence,SlicePath.move,List.map_ofFn,comp_def]

def tests (a : Times k) (F : Tests k) : Tests k := fun i => move (a i,0) (F i)

theorem test_cont (F : Tests k) : Continuous (fun a => tests a F) :=
  continuous_pi fun i => (SchwartzMoves.orbit (F i)).comp ((continuous_apply i).prodMk continuous_const)

theorem restrict (a r : Times k) (F : Tests k) : q (r+a) (tests a F) = q r F := by
  funext i
  refine SharpBoost.restrict_eq _ _ _ _ (fun x => ?_)
  change F i (r i + a i - a i,x-0) = _
  rw [add_sub_cancel_right,sub_zero]

theorem row (r : Times k) (s : ℝ) (y : ℝ) (F : Tests k) :
    TimeGram.row (r+fun _ => s) y (tests (fun _ => s) F) =
      SlicePath.move s (TimeGram.row r y F) := by
  rw [TimeGram.row,restrict,TimeGram.row,← sequence_add]
  have e : positions (r+fun _ => s) y = fun i => positions r y i+s := by
    funext i
    simp only [positions,TimeGaps.line,Pi.add_apply,ofReal_add]
    ring
  rw [e]

end
end Theory.TimeShift
