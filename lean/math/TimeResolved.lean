import math.TimeOrdering
import math.SignalTube

/-!
# Ordered Euclidean tests generate each sharp vector

Time bumps supported inside disjoint intervals form an approximate
identity. Each regularized packet is the vector of an ordered joint
test. Its limit against any fixed vector is the sharp vector.
-/
namespace Theory.TimeResolved
open Filter Topology MeasureTheory Finset Complex
open SectionDecay (Times Tests Profiles q)
open TimeLayers (positive)
open SignalLimit (focus weight)
open SharpAnalytic (tube)
open FiniteTube (axis)

open SchwingerGrowth (Points Joint tensor)

open BulkPackets (Slab)
open scoped InnerProductSpace ContDiff
noncomputable section
variable {k : ℕ} {t r : ℝ} {s : Times k}

theorem order (h : axis s ∈ tube k) : StrictMono s := by
  cases k with
  | zero => intro i; exact Fin.elim0 i
  | succ n => simpa [axis] using SignalTube.monotone h

theorem small (F : Tests k) (h : axis s ∈ tube k) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), TimeEuclidean.Ordered (focus s F r) := by
  have e : ∀ᶠ u in 𝓝 s, axis u ∈ tube k :=
    (SharpRotation.axis_cont.tendsto s).eventually (SharpAnalytic.opened.eventually_mem h)
  obtain ⟨δ,p,d⟩ := Metric.eventually_nhds_iff.mp e
  filter_upwards [Ioo_mem_nhdsGT p] with r hr
  intro x b
  let u : Times k := fun i => (x i).1
  have m : weight s hr.1 u ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    have a := b i
    rw [focus,dite_eq_left hr.1,SliceApprox.smooth_apply] at a
    exact left_ne_zero_of_mul a
  have c : axis u ∈ tube k := d ((SignalLimit.nearby m).trans_lt hr.2)
  exact ⟨SharpWard.positive c,order c⟩

theorem compact (F : Tests k) (a : ∀ i, HasCompactSupport ⇑(F i)) (hr : 0 < r) :
    ∀ i, HasCompactSupport ⇑(focus s F r i) := by
  intro i
  refine PlaneFocus.Part.compact ?_ (a i)
  intro x b
  rw [focus,dite_eq_left hr,SliceApprox.smooth_apply] at b
  exact right_ne_zero_of_mul b

theorem slab (F : Tests k) (h : axis s ∈ tube k) (hr : 0 < r) :
    ∀ i, Slab (focus s F r i) := by
  intro i
  rw [focus,dite_eq_left hr]
  exact SliceApprox.slab _ (SharpWard.positive h i).le _

theorem pure_source (F : Tests k) (a : ∀ i, HasCompactSupport ⇑(F i))
    (b : TimeEuclidean.Ordered F) : ∃ P : SchwingerShift.source k,
      ∀ x, P.val x = tensor (fun i => ⇑(F i)) x := by
  let f := tensor (fun i => ⇑(F i))
  have c : HasCompactSupport f := by
    apply HasCompactSupport.intro (isCompact_univ_pi fun i => (a i).isCompact)
    intro x hx
    by_contra u
    exact hx (fun i _ => subset_tsupport _ (show F i (x i) ≠ 0 from
      fun z => u (prod_eq_zero (mem_univ i) z)))
  have d : ContDiff ℝ ∞ f := contDiff_prod
    (f := fun i : Fin k => fun x : Points k => F i (x i))
    fun i _ => ((F i).smooth ⊤).comp (by fun_prop)
  let P : Joint k := c.toSchwartzMap d
  have m : P ∈ SchwingerShift.source k := by
    intro x q
    by_contra u
    exact q (b x fun i z => u (prod_eq_zero (mem_univ i) z))
  exact ⟨⟨P,m⟩,fun _ => rfl⟩

end
end Theory.TimeResolved
