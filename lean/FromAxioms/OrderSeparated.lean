import FromAxioms.OrderBoost
import FromAxioms.TimeBoost

/-!
# The retarded commutator on time-separated tests

When the two selected supports are in a strict time order, the
restricted boundary reduces either to the ordinary commutator or
to zero. The restrictions are only on those two tests.
-/
namespace FromAxioms.OrderCut
open Function Filter Topology MeasureTheory
open SectionDecay (Times Profiles Tests q)
open TimeKernel (J)
open ScalarTransfer (Model)
open SmearFourth (Weak)
open BulkDistribution (Plane Test)
open PlaneAction (boost)
open PlaneWard (vary)
noncomputable section
variable (c : OrderCut) {t : ℝ} {ht : Weak t} (A : Model ht)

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

theorem full (b : Bool) (F : Tests c.size) (o : c.Ordered b F) :
    c.form A b F = TimeBoost.form A c.size F := by
  refine tendsto_nhds_unique_of_eventuallyEq (c.together A b F) (TimeBoost.boundary A F) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have p : 0 < y := hy
  unfold J
  congr 1
  funext r
  have e : c.kernel A y r y (q r F) = TimeSample.sample A (y • TimeGaps.speed) F r := by
    rw [c.positive A p _ p,c.same,TimeSample.sample]
  rw [← e]
  by_cases u : r ∈ c.window b
  · rw [c.inside A b y r u]
  rw [c.outside A b y r u]
  exact (Classical.byContradiction (fun a => u (c.support b F o _ a)) :
    c.kernel A y r y (q r F) = 0).symm

theorem empty (b : Bool) (F : Tests c.size) (o : c.Ordered (!b) F) :
    c.form A b F = 0 := by
  refine tendsto_nhds_unique_of_eventuallyEq (c.together A b F) tendsto_const_nhds ?_
  refine Eventually.of_forall fun y => ?_
  have e : (fun r => c.restricted A b y r y (q r F)) = fun _ => 0 := by
    funext r
    by_cases u : r ∈ c.window b
    · rw [c.inside A b y r u]
      by_contra p
      have h := c.support (!b) F o _ p
      cases b
      · exact (show r c.j < r c.i from u).asymm (show r c.i < r c.j from h)
      exact (show r c.i < r c.j from u).asymm (show r c.j < r c.i from h)
    rw [c.outside A b y r u]
    rfl
  change J (c.restricted A b y) F y = 0
  rw [J,e,integral_zero]

theorem forward (F : Tests c.size) (o : Earlier (F c.i) (F c.j)) :
    c.retarded A F = TimeBoost.form A c.size F - TimeBoost.form A c.size (F ∘ c.flip) := by
  have e : c.Ordered false (F ∘ c.flip) := by
    change Earlier (F (c.flip c.j)) (F (c.flip c.i))
    rw [flip_j,flip_i]
    exact o
  rw [retarded,c.full A true F o,c.full A false _ e]

theorem backward (F : Tests c.size) (o : Earlier (F c.j) (F c.i)) :
    c.retarded A F = 0 := by
  have e : c.Ordered true (F ∘ c.flip) := by
    change Earlier (F (c.flip c.i)) (F (c.flip c.j))
    rw [flip_i,flip_j]
    exact o
  rw [retarded,c.empty A true F o,c.empty A false _ e,sub_zero]

theorem exchange (h : 2*t ≤ UniformClustering.radius) (F : Tests c.size) {a b : ℝ}
    (p : Earlier (boost.pull a (F c.i)) (boost.pull a (F c.j)))
    (q : Earlier (boost.pull b (F c.j)) (boost.pull b (F c.i))) :
    TimeBoost.form A c.size F = TimeBoost.form A c.size (F ∘ c.flip) := by
  have e := (c.invariant A h F a).trans (c.invariant A h F b).symm
  rw [c.forward A _ p,c.backward A _ q,TimeBoost.invariant A h,
    show (vary boost a F ∘ c.flip) = vary boost a (F ∘ c.flip) from rfl,
    TimeBoost.invariant A h] at e
  exact sub_eq_zero.mp e

end
end FromAxioms.OrderCut
