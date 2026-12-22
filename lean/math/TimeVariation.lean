import math.TimePlane
import math.TimeFlux

/-!
# Boost variation as a divergence

On a horizontal section the analytic rotation identity writes the
boost variation as a sum of time derivatives, up to terms proportional
to the depths. All terms are integrable before taking boundary values.
-/
namespace Theory.TimeVariation
open Function Finset Complex
open BulkDistribution (Test)
open PlaneAction (boost)
open PlaneWard (generator X T)
open SliceSmooth (time space)
open TimePlane (place)

open TimeFlux (Current)
open SectionDecay (Times Tests q)
open SliceMaps (restrict)
open SharpAnalytic (tube)

open FiniteTube (axis)
noncomputable section
variable {k : ℕ} {t : ℝ} {s : Times k}

def slot (i : Fin k) (L : Test →L[ℝ] Test) (F : Tests k) := update F i (L (F i))

def gen := generator boost

theorem gen_read (f : Test) : gen f = time (X f) + T (space f) := by
  rw [gen,PlaneWard.gen,SharpBump.commute]
  change _ + (1:ℝ) • T (space f) = _
  rw [one_smul]

theorem time_read (r : ℝ) (f : Test) : restrict r (T f) = r • restrict r f := by
  apply Subtype.ext
  ext x
  change (1+|x|)^2 * T f (r,x) = r*((1+|x|)^2*f (r,x))
  rw [PlaneWard.T_read]
  ring

theorem q_move (r : Times k) (F : Tests k) (f : Test) (i : Fin k) (x : ℝ) :
    q (update r i x) (update F i f) = update (q r F) i (restrict x f) := by
  funext j
  by_cases h : j = i
  · subst j; simp only [q,update_self]
  simp only [q,update_of_ne h]

end
end Theory.TimeVariation
