import math.SharpLine
import math.SharpWard

/-!
# Analytic Ward identity in the ordered tube

The spatial sections and the complex time variables are independent.
Translate the representatives of the sections to the desired Euclidean
times, then use one-variable analytic uniqueness. The sign of the
spatial term follows from the factor of minus i in the time variable.
-/
namespace Theory.SharpBoost
open Function Finset Complex
open BulkDistribution (Test)

open PlaneWard (X)
open SliceSmooth (space)
open SliceMaps (restrict)
open SharpAnalytic (tube)
open FiniteTube (axis)
open TimeGaps (Points)
open SectionDecay (Profiles Tests Times q)
open SchwartzMoves (move)
noncomputable section
variable {k : ℕ} {t : ℝ}

theorem update_q (r : Times k) (F : Tests k) (i : Fin k) (f : Test) :
    q r (update F i f) = update (q r F) i (restrict (r i) f) := by
  funext j
  by_cases p : j = i
  · subst j; simp only [q,update_self]
  simp only [q,update_of_ne p]

def atTime (s r : ℝ) (f : Test) := move (s-r,0) f

theorem atTime_read (s r : ℝ) (f : Test) (x : ℝ) :
    atTime s r f (s,x) = f (r,x) := by
  change f (s-(s-r),x-0) = _
  rw [sub_sub_cancel,sub_zero]

theorem atTime_space (s r : ℝ) (f : Test) (x : ℝ) :
    space (atTime s r f) (s,x) = space f (r,x) := by
  have e := SharpBump.horizontal (atTime s r f) s x
  simp only [atTime_read] at e
  exact e.unique (SharpBump.horizontal f r x)

theorem restrict_eq (s r : ℝ) (f g : Test) (e : ∀ x, f (s,x) = g (r,x)) :
    restrict s f = restrict r g := by
  apply Subtype.ext
  ext x
  rw [SliceMaps.restrict_apply,SliceMaps.restrict_apply,SliceSections.apply,SliceSections.apply,e]

def adjusted (s r : Times k) (F : Tests k) : Tests k :=
  fun i => atTime (s i) (r i) (F i)

theorem q_adjusted (s r : Times k) (F : Tests k) : q s (adjusted s r F) = q r F :=
  funext fun i => restrict_eq _ _ _ _ (atTime_read (s i) (r i) (F i))

end
end Theory.SharpBoost
