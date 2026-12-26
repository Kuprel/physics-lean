import CheckReturn
import math.WilsonShell

/-!
# Stress insertions on a large shell between two clusters
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

namespace Reflected
open Wilson Wilson.ObservablePhases Function
open scoped Classical

variable {g : GaugeGroup} {C : WilsonFamily g}
  {T : Hierarchy C} {B : Maxwell.Reference g} {D : WilsonData B C}
  {p : ℕ → ℕ} {V : PeriodPointTable C} {n : ℕ}

open WilsonAxes WilsonTime
variable {c h α : ℝ} {u w : Raw C} {v : List C.Token}

open WilsonShell
variable {L R : ℝ} {b : List C.Token}

def Inside (R : ℝ) (w : Raw C) := ∀ z ∈ w, ‖z.1‖ ≤ R

theorem Inside.below {e : Spacetime} (d : Inside R w) (p : ‖e‖ = 1) : Below e R w := by
  intro z hz
  exact (real_inner_le_norm e _).trans (by rw [p,one_mul]; exact d z hz)

theorem Inside.above {e : Spacetime} (d : Inside R w) (p : ‖e‖ = 1) : Above e (-R) w := by
  have i := d.below (show ‖-e‖ = 1 by rw [norm_neg,p])
  intro z hz
  have a := i z hz
  rw [inner_neg_left] at a
  exact neg_le.mp a

theorem Below.append {e : Spacetime} (a : Below e h u) (f : Below e h w) : Below e h (u++w) :=
  fun z hz => (List.mem_append.mp hz).elim (a z) (f z)

theorem move_move (x y : Spacetime) (w : Raw C) :
    move x (move y w) = move (y+x) w := by simp only [move,List.map_map,comp_def,add_assoc]

theorem move_time (t : ℝ) (w : Raw C) : move (t • WilsonShell.up) w = shift t w := by
  rw [shift,EuclideanData.along_eq]
  rfl

end Reflected

end
end WilsonPublicCheck
