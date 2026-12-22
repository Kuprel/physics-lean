import math.SignalEdge

/-!
# The three disconnected pairings at positive imaginary depth

Inside each pair, only the difference of its two velocities matters.
Translation invariance puts the two-point factors on the same analytic
line as their slots in the four-point moment.
-/
namespace Theory.SignalPairs
open SignalEdge (motion)
open SignalLaw (Law)
open SectionDecay (Tests Times)
open TimeGaps (speed)

open BulkDistribution (Test)
open SchwartzMoves (move)
noncomputable section

abbrev Index := Fin 4
def pair {α : Type*} (F : Fin 4 → α) (i j : Index) : Fin 2 → α := ![F i,F j]
def rate (i j : Index) := speed j-speed i

theorem positive {i j : Index} (h : i < j) : 0 < rate i j := by
  have p : (i.val : ℝ) < j.val := Nat.cast_lt.mpr h
  unfold rate speed
  linarith

def fourth (u : ℂ) (v : Index → Index → ℂ) :=
  u - v 0 1 * v 2 3 - v 0 2 * v 1 3 - v 0 3 * v 1 2

end
end Theory.SignalPairs
