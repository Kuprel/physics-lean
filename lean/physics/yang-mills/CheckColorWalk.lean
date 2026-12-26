import CheckAdjoint
import math.WilsonBarriers

/-!
# Lazy adjoint averaging on the Wilson lattice

The walk uses the original positive-link convention and counts
each orientation once. Time distance is measured on the circle.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open WilsonWalk
namespace Blocking
open YM YM.Lattice YM.Wilson
open scoped Classical

variable {G : Gauge} {c : Side}

abbrev Move := Option (Axis × Bool)

def board (c : Side) : Board (Site c) Move where
  next x j := match j with
    | none => x
    | some (i,b) => x + (Step.mk i b).vec
  rest := none
  stay _ := rfl

theorem chance (c : Side) : (board c).chance = 1/9 := by
  norm_num [Board.chance,Move,Axis]

def colorWalk (U : Config G c) : Rotation (board c) G.Color where
  act x j := match j with
    | none => LinearIsometry.id
    | some (i,b) => rotate G ((Step.mk i b).read U x)
  fixed _ _ := rfl

theorem apply_color {Ω : Type} [TopologicalSpace Ω] (g : Ω → G.El) (v : C(Ω,G.Color))
    (p : Continuous g) : Continuous (fun w => rotate G (g w) (v w)) := by
  have r := (rotate_cont G).comp (p.prodMk v.continuous)
  exact r

theorem smooth_color (G : Gauge) (c : Side) :
    SmoothTurns (colorWalk (G := G) (c := c)) := by
  intro x j f
  rcases j with _|⟨i,_|_⟩
  · exact f.continuous
  · have q : Continuous (fun U : Config G c => U (x,i)) := continuous_apply _
    exact apply_color (fun U : Config G c => U (x,i)) f q
  · have q : Continuous (fun U : Config G c => U (x-step i,i)) := continuous_apply _
    exact apply_color (fun U : Config G c => (U (x-step i,i))⁻¹) f q.inv

def height (x : Site c) := WilsonLocal.circle (x timeAxis)

theorem slow_height (c : Side) : (board c).Slow height := by
  intro x j
  rcases j with _|⟨i,_|_⟩
  · exact Nat.le_succ _
  · change height x ≤ height (x + step i) + 1
    by_cases e : timeAxis = i
    · simpa [height,e] using (WilsonLocal.circle_step (x timeAxis)).2
    · simp [height,e]
  · change height x ≤ height (x + -step i) + 1
    by_cases e : timeAxis = i
    · have t := (WilsonLocal.circle_step (x timeAxis + -1)).1
      rw [add_assoc,neg_add_cancel,add_zero] at t
      simpa [height,e] using t
    · simp [height,e]

theorem color_route (x : Site c) (U : Config G c) (a : Walk) (v : G.Color) :
    Route (colorWalk U) a.length x (stop x a) v (G.adjoint (travel U x a) v) := by
  induction a generalizing x with
  | nil =>
    simp only [stop,List.length_nil,travel,G.adjoint_one]
    exact .zero x v
  | cons d w ih =>
    rw [List.length_cons,travel,G.adjoint_mul,stop]
    exact .more x (some (d.dir,d.neg)) (ih (x + d.vec))

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.chance
#print axioms WilsonPublicCheck.Blocking.smooth_color
#print axioms WilsonPublicCheck.Blocking.slow_height
#print axioms WilsonPublicCheck.Blocking.color_route
