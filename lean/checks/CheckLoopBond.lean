import checks.CheckLoopJoined
import checks.CheckLoopSite

/-!
# Interleaving link and site reflection on the periodic torus

For every pair of heights below the half-period the matrix of mean
rectangles at heights a+b+1 is positive. Together with the site cut
this proves log convexity in either side through length L−1. A positive
elementary trace then gives an area lower bound for all these loops.
-/
namespace WilsonPublicCheck.Creutz
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

attribute [local instance] Mirror.periodic_prob
open LoopBounds
variable {g : GaugeGroup} {l : ℕ+} {i : Axis} {T m n : ℕ}
  (ν : Measure g.image) [IsProbabilityMeasure ν] (β : ℝ)

def first (g : GaugeGroup) (l : ℕ+) (i : Axis) (r n : ℕ) :
    C(Configuration g l × Configuration g l,g.image) :=
  ⟨fun p => archMap g l i r n p.1,(archMap g l i r n).continuous.comp continuous_fst⟩

def second (g : GaugeGroup) (l : ℕ+) (i : Axis) (r n : ℕ) :
    C(Configuration g l × Configuration g l,g.image) :=
  ⟨fun p => archMap g l i r n p.2,(archMap g l i r n).continuous.comp continuous_snd⟩

theorem link_test (h : l.val = 2*T) (q : 0 ≤ β) (i : Axis) (r n m : ℕ) :
    LoopPair.Test (pairs l ν) (weightPair l T ν β) (first g l i r n) (first g l i r m)
      (second g l i r n) (second g l i r m) := by
  intro f c a b
  exact pair_positive ν β h q (f := fun U => a*f (archMap g l i r n U) + b*f (archMap g l i r m U))
    ((continuous_const.mul (c.comp (archMap _ _ _ _ _).continuous)).add
      (continuous_const.mul (c.comp (archMap _ _ _ _ _).continuous)))

variable [ν.IsHaarMeasure]

theorem link_compare (h : l.val = 2*T) (t : 2 ≤ T) (q : 0 ≤ β) (s : i ≠ timeAxis)
    (a : n < T) (b : m < T) (r : ℕ) :
    W ν β l i r (m+(1+n))^2 ≤ W ν β l i r (n+(1+n))*W ν β l i r (m+(1+m)) := by
  have v := pair_read ν β h t s b a r
  rw [show n+(1+m)=m+(1+n) by omega] at v
  exact LoopPair.determinant _ _ _ _ _ _ (colour g) (link_test ν β h q i r n m)
    (pair_read ν β h t s a a r) (pair_read ν β h t s a b r) v (pair_read ν β h t s b b r)

theorem link_step (h : l.val = 2*T) (t : 2 ≤ T) (q : 0 ≤ β) (s : i ≠ timeAxis)
    (r k : ℕ) (b : 2*k+3 < l.val) :
    W ν β l i r (2*k+2)^2 ≤ W ν β l i r (2*k+1)*W ν β l i r (2*k+3) := by
  have w := link_compare ν β h t q s (show k < T by omega) (show k+1 < T by omega) r
  rwa [show k+1+(1+k)=2*k+2 by omega,show k+(1+k)=2*k+1 by omega,
    show k+1+(1+(k+1))=2*k+3 by omega] at w

theorem along (h : l.val = 2*T) (t : 2 ≤ T) (q : 0 ≤ β) (s : i ≠ timeAxis) (r : ℕ) :
    ConvexSteps (l.val-1) (W ν β l i r) :=
  interleave (fun k a => site_step ν β h s r k (by omega))
    (fun k a => link_step ν β h t q s r k (by omega))

theorem across_base (h : l.val = 2*T) (t : 2 ≤ T) (q : 0 ≤ β) (s : i ≠ timeAxis) (r : ℕ) :
    ConvexSteps (l.val-1) (fun k => W ν β l i k r) := by
  have e : (fun k => W ν β l i k r) = W ν β l i r := funext fun k => symmetry i r k ν β l
  rw [e]
  exact along ν β h t q s r

theorem loop_area (h : l.val = 2*T) (t : 2 ≤ T) (q : 0 ≤ β) (s : i ≠ timeAxis)
    (b : 0 < W ν β l i 1 1) {r u : ℕ} (x : r < l.val) (y : u < l.val) :
    0 < W ν β l i 1 1 ^ (r*u) ∧ W ν β l i 1 1 ^ (r*u) ≤ W ν β l i r u := by
  refine LoopBounds.area (fun k => zero_height i k ν β l) (fun k => ?_)
    (along ν β h t q s) (across_base ν β h t q s 1) b (by omega) (by omega)
  exact (symmetry i k 0 ν β l).trans (zero_height i k ν β l)

theorem loop_positive (h : l.val = 2*T) (t : 2 ≤ T) (q : 0 ≤ β) (s : i ≠ timeAxis)
    (b : 0 < W ν β l i 1 1) {r u : ℕ} (x : r < l.val) (y : u < l.val) :
    0 < W ν β l i r u := by
  obtain ⟨p,a⟩ := loop_area ν β h t q s b x y
  exact p.trans_le a

end
end WilsonPublicCheck.Creutz

#print axioms WilsonPublicCheck.Creutz.first
#print axioms WilsonPublicCheck.Creutz.second
#print axioms WilsonPublicCheck.Creutz.link_test
#print axioms WilsonPublicCheck.Creutz.link_compare
#print axioms WilsonPublicCheck.Creutz.link_step
#print axioms WilsonPublicCheck.Creutz.along
#print axioms WilsonPublicCheck.Creutz.across_base
#print axioms WilsonPublicCheck.Creutz.loop_area
#print axioms WilsonPublicCheck.Creutz.loop_positive
