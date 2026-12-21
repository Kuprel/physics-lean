import math.LoopCurve
import math.LoopPhysical

/-!
# Separate convexity of the physical logarithm

The space and time sides are treated independently. These shape
restrictions apply directly to the infinite-volume values.
-/
namespace Theory.LoopBounds
noncomputable section
set_option autoImplicit false

open Filter Topology StepIntervals

open Set UnsolvedTargets.Infrared
attribute [local instance] inhabited_boxes
variable {p : Loops} {L : ℕ → ℕ → ℕ} {c : ℕ → ℕ → Counter}

theorem Layout.fine_boxes (a : Layout p L) :
    Tendsto (fun x : ℕ × ℕ => p.denominator x.2) boxes atTop :=
  tendsto_atTop.2 fun K => eventually_curry_iff.mpr
    (Eventually.of_forall fun _ => a.fine.eventually (eventually_ge_atTop K))

theorem Layout.contains (a : Layout p L) (s : ℝ) (b : 0 < s) :
    ∀ᶠ x in boxes, tickAt (p.denominator x.2) s ≤ L x.1 x.2 := by
  obtain ⟨K,k⟩ := exists_nat_gt s
  have w : ∀ᶠ x in boxes, K*p.denominator x.2 ≤ L x.1 x.2 :=
    eventually_curry_iff.mpr (a.size _)
  have g := make_mesh a.fine_boxes w
  exact (g.inside (g.tick b.le) k).mono fun _ e => e.le

theorem Layout.physical_limit (a : Layout p L) (r : RationalLimits p c)
    {x y : ℝ} (b : 0 < x) (e : 0 < y) :
    Tendsto (fun w => rounded p c x y w.1 w.2) boxes (𝓝 (volumeValue p c x y)) :=
  Theory.Creutz.boxed (w:=rounded p c x y) ⟨_,a.values r b e⟩

structure ConvexRows (G : ℝ → ℝ → ℝ) : Prop where
  space : ∀ y : ℝ, 0 < y → ConvexOn ℝ (Ioi 0) (fun x => G x y)
  time : ∀ x : ℝ, 0 < x → ConvexOn ℝ (Ioi 0) (G x)

theorem Layout.convexity (a : Layout p L) (r : RationalLimits p c) :
    ConvexRows (volumeValue p c) := by
  have s : ∀ᶠ u in boxes, Separate (L u.1 u.2) (normalized p c u.1 u.2) :=
    eventually_curry_iff.mpr (a.law.mono fun v e =>
      e.mono fun n k => k.separate (c v n))
  constructor
  · intro y h
    refine convex_limit (l:=boxes) (L:=fun u => L u.1 u.2) (d:=fun u => p.denominator u.2)
      (g:=fun x => volumeValue p c x y) (v:=fun u k =>
      normalized p c u.1 u.2 k (tickAt (p.denominator u.2) y))
      a.fine_boxes a.contains ?_ (fun x b => a.physical_limit (x:=x) (y:=y) r b h)
    exact (s.and (a.contains y h)).mono fun _ e => e.1.horizontal _ e.2
  intro x h
  refine convex_limit (l:=boxes) (L:=fun u => L u.1 u.2) (d:=fun u => p.denominator u.2)
    (g:=volumeValue p c x) (v:=fun u =>
    normalized p c u.1 u.2 (tickAt (p.denominator u.2) x))
    a.fine_boxes a.contains ?_ (fun y b => a.physical_limit (x:=x) (y:=y) r h b)
  exact (s.and (a.contains x h)).mono fun _ e => e.1.vertical _ e.2

end
end Theory.LoopBounds
