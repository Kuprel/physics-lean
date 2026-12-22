import math.OrderFlux
import math.TimeVariation
import math.TimeGram
import math.WightmanDomain

/-!
# The retarded commutator on time-separated tests

When the two selected supports are in a strict time order, the
restricted boundary reduces either to the ordinary commutator or
to zero. The restrictions are only on those two tests.
-/
namespace Theory.OrderCut
open Function Filter Topology MeasureTheory
open SectionDecay (Times Profiles Tests q)
open TimeKernel (J)

open BulkDistribution (Plane Test)
open PlaneAction (boost)
open PlaneWard (vary)
noncomputable section
variable (c : OrderCut) {t : ℝ}

def Earlier (f g : Test) :=
  ∀ x y : Plane, f x ≠ 0 → g y ≠ 0 → x.1 < y.1

theorem visible {s : ℝ} {f : Test} (p : SliceMaps.restrict s f ≠ 0) :
    ∃ x : ℝ, f (s,x) ≠ 0 := by
  by_contra! e
  apply p
  apply Subtype.ext
  ext x
  rw [SliceMaps.restrict_apply,SliceSections.apply,e,mul_zero]
  rfl

def Ordered (b : Bool) (F : Tests c.size) :=
  if b then Earlier (F c.i) (F c.j) else Earlier (F c.j) (F c.i)

theorem support (b : Bool) (F : Tests c.size) (o : c.Ordered b F)
    {r : Times c.size} (g : SectionTransport.Operator c.size ℂ) (h : g (q r F) ≠ 0) :
    r ∈ c.window b := by
  have e (m : Fin c.size) : q r F m ≠ 0 :=
    fun p => h (g.toMultilinearMap.map_coord_zero m p)
  obtain ⟨x,p⟩ := visible (e c.i)
  obtain ⟨y,l⟩ := visible (e c.j)
  cases b
  · exact o _ _ l p
  exact o _ _ p l

end
end Theory.OrderCut
