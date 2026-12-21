import checks.CheckLoopBond
import math.LoopGram
import math.LoopHankel

/-!
# Wilson rectangles as positive Hankel forms

Both reflection cuts test a linear combination of any finite number of
open paths. No limit or exponential decay estimate is used.
-/
namespace WilsonPublicCheck.Creutz
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

attribute [local instance] Mirror.periodic_prob
open LoopBounds LoopPair
variable {g : GaugeGroup} {l : ℕ+} {T : ℕ} {i : Axis}
  (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] (β : ℝ)
  {k : ℕ} (r : ℕ) (u : Fin k → ℕ)

theorem site_many (h : l.val = 2*T) (s : i ≠ timeAxis) (b : ∀ j, u j ≤ T)
    (a : Fin k → ℝ) :
    0 ≤ ∑ j, ∑ m, a j*a m * W ν β l i r (u m+u j) := by
  let A := fun j => archMap g l i r (u j)
  refine gram (wilsonLaw g l β ν) 1 A (fun j => (A j).comp (reversal g l)) (colour g)
    ?_ (fun j m => W ν β l i r (u m+u j)) (fun j m => site_cross ν β l s r _ _) a
  intro F c z
  have q : T < l.val := by rw [h]; have p := half_positive h; omega
  let f : C(Configuration g l,ℝ) :=
    ⟨fun U => ∑ j, z j*F (A j U), continuous_finsetSum _ fun j _ =>
      continuous_const.mul (c.comp (A j).continuous)⟩
  have v : Uses (front l T ∪ walls l T) f := by
    intro U V e
    change (∑ j, z j * F (A j U)) = ∑ j, z j * F (A j V)
    exact Finset.sum_congr (rfl : (Finset.univ : Finset (Fin k)) = _) fun j _ =>
      congrArg (fun x => z j * F x) (arch_reads (r:=r) s q (b j) e)
  simp only [ContinuousMap.one_apply,one_mul]
  exact site_positive ν β h f v

theorem link_many (h : l.val = 2*T) (t : 2 ≤ T) (q : 0 ≤ β)
    (s : i ≠ timeAxis) (b : ∀ j, u j < T) (a : Fin k → ℝ) :
    0 ≤ ∑ j, ∑ m, a j*a m * W ν β l i r (u m+(1+u j)) := by
  refine gram (pairs l ν) (weightPair l T ν β)
    (fun j => first g l i r (u j)) (fun j => second g l i r (u j)) (colour g)
    ?_ (fun j m => W ν β l i r (u m+(1+u j))) (fun j m => pair_read ν β h t s (b j) (b m) r) a
  intro F c z
  exact pair_positive ν β h q (f := fun U => ∑ j, z j*F (archMap g l i r (u j) U))
    (continuous_finsetSum _ fun j _ => continuous_const.mul (c.comp (archMap _ _ _ _ _).continuous))

theorem loop_hankel (h : l.val = 2*T) (t : 2 ≤ T) (q : 0 ≤ β) (s : i ≠ timeAxis) :
    Hankel (l.val-1) (W ν β l i r) := by
  intro p n v a b z
  rcases (show p = 0 ∨ p = 1 by omega) with rfl|rfl
  · simp only [zero_add]
    exact site_many ν β r v h s (fun j => by have := b j; omega) z
  exact link_many ν β r v h t q s (fun j => by have := b j; omega) z

theorem hankel_width (h : l.val = 2*T) (t : 2 ≤ T) (q : 0 ≤ β) (s : i ≠ timeAxis) :
    Hankel (l.val-1) (fun j => W ν β l i j r) := by
  have e : (fun j => W ν β l i j r) = W ν β l i r := funext fun j => symmetry i r j ν β l
  rw [e]
  exact loop_hankel ν β r h t q s

end
end WilsonPublicCheck.Creutz

#print axioms WilsonPublicCheck.Creutz.site_many
#print axioms WilsonPublicCheck.Creutz.link_many
#print axioms WilsonPublicCheck.Creutz.loop_hankel
#print axioms WilsonPublicCheck.Creutz.hankel_width
