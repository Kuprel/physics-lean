import CheckOverlap

/-!
# Connected crossings forced by a change in a normalized Wilson insertion

The only residual ratios are signed sums on the complement of the two
grown supports, divided by the full positive gas. The growth starts
at a genuine source label and every later label touches the current
difference of exclusions.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section

open WilsonCovers
namespace Blocking
open YM YM.Lattice YM.Wilson YM.RG YM.Source YM.Labels
open scoped Classical

variable {G : Gauge} {c : Side} {X : Support c} {U V : Config G c}

variable {d : ℕ} {F : Frame G d} {o : Site c} {P : Coefficient F c}
  {A : Hol G} {R : Rep G c} {κ B : ℝ} {n : ℕ}
open Real

open WilsonPacking
variable {w : ℝ} {H : Activities G c} {p : BudgetPoint}

def outsideGas (R : Rep G c) (U : Config G c) :=
  sector (footprint R.activities) (inventory R.activities) (flags R.p.threshold U)
    (charge R.activities U)

theorem outside_empty_eq (R : Rep G c) (U : Config G c) :
    outsideGas R U ∅ = (gas R U : ℂ) := by
  rw [outsideGas,sector_empty,gas,ordinary_id]

def amplification (R : Rep G c) (U V : Config G c) (Y T : Support c) :=
  WilsonPacking.envelope (outsideGas R U) (outsideGas R V) Y T / (gas R U * gas R V)

def sourceLive (P : Coefficient F c) (R : Rep G c) (U V : Config G c) :=
  emits (footprint R.activities) (inventory R.activities)
    (flags R.p.threshold U) (flags R.p.threshold V)
    (fun i => P.forced i U) (fun i => P.forced i V) ∅

def growth (P : Coefficient F c) (R : Rep G c) (U V : Config G c) :=
  Spread (footprint R.activities) (work R.activities R.p) (sourceLive P R U V)
    (emits (footprint R.activities) (inventory R.activities)
      (flags R.p.threshold U) (flags R.p.threshold V)
      (charge R.activities U) (charge R.activities V))

def leaves (o : Site c) (p : BudgetPoint) (n : ℕ) (Y T : Support c) :=
  ¬contained {y | separation o y < n*(2*p.B+1)} Y T

theorem forces_origin (s : P.Format o A R) {i : ℕ} (v : sourceLive P R U V i) :
    o ∈ footprint R.activities i := by
  apply s.carried i
  intro e
  simp [sourceLive,emits,live,e] at v

theorem growth_cost (s : P.Format o A R) {k : ℕ} {Y T : Support c}
    (a : growth P R U V Y T k) (m : leaves o R.p n Y T) : n ≤ k := by
  apply Spread.cross a _ _ (by omega : 0 < 2*R.p.B+1) m
  · exact fun i r y b => (Nat.le_succ _).trans (cover_span R.p.B (forces_origin s r) b)
  exact fun i x r y b => (separation_triangle o x y).trans
    (Nat.add_le_add_left ((Nat.le_succ _).trans (cover_span R.p.B r b)) _)

def response (P : Coefficient F c) (R : Rep G c) (U : Config G c) :=
  (∑' b, P.marked R b U) / (gas R U : ℂ)

theorem response_eq (P : Coefficient F c) (R : Rep G c) (U : Config G c) :
    response P R U =
      WilsonPacking.signal (footprint R.activities) (inventory R.activities)
        (flags R.p.threshold U) (charge R.activities U) (fun i => P.forced i U) := by
  rw [WilsonPacking.signal,sector_empty,← ordinary_id]
  rfl

def surplus (p : BudgetPoint) (w : ℝ) :=
  p.supportExponent - 2*w*(((2*p.B+1)^4 : ℕ) : ℝ)

theorem response_crossing (a : 0 < R.eval U) (b : 0 < R.eval V)
    (h : R.activities.KBound R.p w) (j : 0 ≤ w) (l : w ≤ 1/2)
    (f : R.activities.ForcedFamily R.p) (s : P.Format o A R) (r : P.remBound o R κ B)
    (e : Agrees (around o R.p.B n) U V)
    {t : ℝ} (p : 0 ≤ t) (z : κ*B*t < ‖response P R V - response P R U‖) :
    ∃ Y T k, growth P R U V Y T k ∧ leaves o R.p n Y T ∧ n ≤ k ∧
      t * exp (surplus R.p w * k) < amplification R U V Y T := by
  rw [response_eq,response_eq] at z
  have d : outsideGas R U ∅ ≠ 0 := by
    rw [outside_empty_eq]
    exact Complex.ofReal_ne_zero.mpr (gas_pos a).ne'
  have c : outsideGas R V ∅ ≠ 0 := by
    rw [outside_empty_eq]
    exact Complex.ofReal_ne_zero.mpr (gas_pos b).ne'
  have g : w ≤ 1 := by linarith
  let Z : Set _ := {y | separation o y < n*(2*R.p.B+1)}
  have x (y) (v : y ∈ Z) : y ∈ flags R.p.threshold U ↔ y ∈ flags R.p.threshold V := by
    have q := agree_inside e (Finset.singleton_nonempty y) (by simpa using
      (show separation o y < n*(2*R.p.B+1) from v))
    have z := flags_agree R.p.threshold U V {y} q
    simpa using (show y ∈ ({y} : Support _) ∩ flags R.p.threshold U ↔
      y ∈ ({y} : Support _) ∩ flags R.p.threshold V by rw [z])
  have m (i) (y : ∀ u ∈ footprint R.activities i, u ∈ Z) :
      charge R.activities U i = charge R.activities V i ∧ P.forced i U = P.forced i V := by
    have v := agree_inside e ((R.activities.forced i).inventory_ne.mono
      (R.activities.forced i).inventory_sup) y
    exact ⟨congrArg Complex.ofReal (UsesFinal.allReads _ _ _ (f.reads i) U V v),
      UsesFinal.allReads _ _ _ (s.supported i) U V v⟩
  obtain ⟨Y,T,k,u,v,z⟩ := crossing_witness (gas_data h g U) (gas_data h g V)
    (by positivity : 0 ≤ 2*w) (step_price j l) (joint_charge h U V) (joint_forced r U V)
    R.p.exponent_pos.le p x m d c z
  refine ⟨Y,T,k,u,v,growth_cost s u v,?_⟩
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (price_lower (R := R) u j) p)
  change _ < WilsonPacking.envelope (outsideGas R U) (outsideGas R V) Y T /
    (‖outsideGas R U ∅‖ * ‖outsideGas R V ∅‖) at z
  rw [outside_empty_eq,outside_empty_eq,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (gas_pos a).le,Real.norm_of_nonneg (gas_pos b).le] at z
  exact z

theorem insertion_crossing (D : SectionData F) (a : 0 < R.eval U) (b : 0 < R.eval V)
    (h : R.activities.KBound R.p w) (j : 0 ≤ w) (l : w ≤ 1/2)
    (f : R.activities.ForcedFamily R.p) (s : P.Format o A R) (r : P.remBound o R κ B)
    (y : Agrees (inspected (D.footprint o)) U V) (e : Agrees (around o R.p.B n) U V)
    {t : ℝ} (p : 0 ≤ t)
    (z : 2 * exp (-R.p.supportExponent*n) * B + κ*B*t <
      ‖quotient P o D R U - quotient P o D R V‖) :
    ∃ Y T k, growth P R U V Y T k ∧ leaves o R.p n Y T ∧ n ≤ k ∧
      t * exp (surplus R.p w * k) < amplification R U V Y T := by
  apply response_crossing a b h j l f s r e p
  rw [quotient_eq a,quotient_eq b,add_sub_add_comm] at z
  rw [norm_sub_rev]
  exact lt_of_add_lt_add_left (lt_of_lt_of_le z
    ((norm_add_le _ _).trans (add_le_add (regular_tail D s r y e) le_rfl)))

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.outside_empty_eq
#print axioms WilsonPublicCheck.Blocking.growth_cost
#print axioms WilsonPublicCheck.Blocking.response_eq
#print axioms WilsonPublicCheck.Blocking.response_crossing
#print axioms WilsonPublicCheck.Blocking.insertion_crossing
