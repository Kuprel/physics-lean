import math.LoopDense
import math.LoopMacroscopic

/-!
# A countable condition on renormalized Wilson loops

Use the same affine normalization at every rectangle in a box.
At fixed period only the rational lengths in a bounded region are
tested. The outer limits are requested separately for each rational
pair.
-/
namespace Theory.LoopBounds
noncomputable section
set_option autoImplicit false

open Filter Topology StepIntervals

open Set UnsolvedTargets.Infrared
attribute [local instance] inhabited_boxes

variable (p : Loops) (c : ℕ → ℕ → Counter) (L : ℕ → ℕ → ℕ)

def logTable (v n i j : ℕ) := Real.log (p.W v n i j)
def normalized (v n : ℕ) := (c v n).apply (logTable p v n)
def rounded (a b : ℝ) (v n : ℕ) :=
  normalized p c v n (tickAt (p.denominator n) a) (tickAt (p.denominator n) b)

def periodValue (v : ℕ) :=
  physical atTop p.denominator (normalized p c v)

def volumeValue :=
  physical boxes (fun x => p.denominator x.2) (fun x => normalized p c x.1 x.2)

structure RationalLimits : Prop where
  fixed : ∀ K : ℕ, ∀ᶠ v in atTop, rationalValues atTop p.denominator (normalized p c v) K
  volume : ∀ a b : ℚ, 0 < (a:ℝ) → 0 < (b:ℝ) → ∃ z, infiniteBox (rounded p c a b) z

structure Layout : Prop where
  fine : Tendsto p.denominator atTop atTop
  size : ∀ K : ℕ, ∀ᶠ v in atTop, ∀ᶠ n in atTop, K*p.denominator n ≤ L v n
  law : ∀ᶠ v in atTop, ∀ᶠ n in atTop, Surface (L v n) (logTable p v n)

def frames (R : ℕ) (x : Box) : Frame :=
  ⟨logTable p x.2.1 x.2.2,L x.2.1 x.2.2,p.denominator x.2.2,
    R*p.denominator x.2.2,x.1*p.denominator x.2.2⟩

variable {p c L}

theorem RationalLimits.box_values (r : RationalLimits p c) (B : ℝ) :
    rationalValues boxes (fun x => p.denominator x.2) (fun x => normalized p c x.1 x.2) B := by
  intro a b h t
  obtain ⟨z,v⟩ := r.volume a b h.1 t.1
  exact ⟨z,Theory.Creutz.boxed v⟩

theorem make_mesh {X : Type*} {l : Filter X} {d J : X → ℕ} {K : ℕ}
    (m : Tendsto d l atTop) (h : ∀ᶠ x in l, K*d x ≤ J x) : Mesh l d J K := by
  refine ⟨m,?_⟩
  filter_upwards [m.eventually (eventually_gt_atTop 0),h] with x u e
  rw [coord,le_div_iff₀ (by positivity)]
  exact_mod_cast e

theorem Layout.fixed (a : Layout p L) (r : RationalLimits p c) (R T : ℕ) :
    ∀ᶠ v in atTop, Grid atTop (fun n => frames p L R (T,v,n)) (c v) (periodValue p c v) R T := by
  filter_upwards [a.size (reachSize R T),a.law,r.fixed (reachSize R T)] with v m t s
  refine ⟨a.fine,fun _ => rfl,fun _ => rfl,m,?_⟩
  intro i j x y u b o e
  exact s.read (make_mesh a.fine m) (t.mono fun n k => k.separate (c v n)) u b o e

theorem Layout.combined (a : Layout p L) (r : RationalLimits p c) (R T : ℕ) :
    Grid boxes (fun x => frames p L R (T,x)) (fun x => c x.1 x.2) (volumeValue p c) R T := by
  have m : Tendsto (fun x : ℕ × ℕ => p.denominator x.2) boxes atTop :=
    tendsto_atTop.2 fun K => eventually_curry_iff.mpr
      (Eventually.of_forall fun _ => a.fine.eventually (eventually_ge_atTop K))
  have w : ∀ᶠ x in boxes, reachSize R T*p.denominator x.2 ≤ L x.1 x.2 :=
    eventually_curry_iff.mpr (a.size _)
  have b : ∀ᶠ x in boxes, Surface (L x.1 x.2) (logTable p x.1 x.2) :=
    eventually_curry_iff.mpr a.law
  refine ⟨m,fun _ => rfl,fun _ => rfl,w,?_⟩
  intro i j x y u v o e
  exact (r.box_values (reachSize R T)).read (make_mesh m w)
    (b.mono fun z k => k.separate (c z.1 z.2)) u v o e

end
end Theory.LoopBounds
