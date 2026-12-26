import CheckMarkerTail
import math.WilsonPacking

/-!
# Absolute estimates for the Wilson large-field gas

The pinned activities have signed weights. Each admissible family
is an exact disjoint cover of the flagged sites by nonempty
inventories. The weighted bounds therefore also control the sum
over spectator terms in a marked configuration.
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

def inventory (H : Activities G c) (i : ℕ) := (H.forced i).inventory

def loadAt (H : Activities G c) (p : BudgetPoint) (U : Config G c) (i : ℕ) :=
  p.mass (H.forced i).support ‖H.K i U‖

theorem gas_exact {b : Finset ℕ} (h : H.admissible p U b) :
    Exact (inventory H) (flags p.threshold U) b :=
  ⟨fun i hi j hj n => (h.1 hi hj n).mono
    (H.forced i).inventory_sup (H.forced j).inventory_sup,h.2⟩

theorem gas_paid (h : H.KBound p w) (a : w ≤ 1)
    (U : Config G c) {t : ℕ → ℝ} (r : ∀ i, t i ≤ loadAt H p U i) :
    Paid (inventory H) t := by
  obtain ⟨e,z,m⟩ := h
  intro x s
  apply le_trans _ ((m x).2.2.trans a)
  apply le_trans _ ((m x).2.1.sum_le_tsum s (fun i _ => (m x).1 i))
  apply Finset.sum_le_sum
  intro i _
  split
  next v =>
    rw [ite_eq_left ((H.forced i).inventory_sup v)]
    exact (r i).trans (mul_le_mul_of_nonneg_left ((z i).2 U) (exp_pos _).le)
  next => exact (m x).1 i

theorem gas_bound (h : H.KBound p w) (a : w ≤ 1) (U : Config G c) :
    Summable (fun b => ‖H.gasOccurrence p b U‖) ∧
      (∑' b, ‖H.gasOccurrence p b U‖) ≤ 1 := by
  have e := gas_paid h a U (fun i => p.loMass (H.forced i).support _ (norm_nonneg (H.K i U)))
  apply exact_series (fun i => (H.forced i).inventory_ne) (fun _ => norm_nonneg _) e
    (D:=flags p.threshold U)
  intro b g
  unfold Activities.gasOccurrence at g ⊢
  split
  next y => exact ⟨gas_exact y,(norm_prod _ _).le⟩
  next y => exact (g (ite_eq_right y)).elim

theorem marked_bound (h : R.activities.KBound R.p w) (a : w ≤ 1)
    (y : Summable (fun i => ‖P.forced i U‖)) :
    Summable (fun b => ‖P.marked R b U‖) ∧
      (∑' b, ‖P.marked R b U‖) ≤ ∑' i, ‖P.forced i U‖ := by
  let H := R.activities
  have e := gas_paid h a U (fun i => R.p.loMass (H.forced i).support _ (norm_nonneg (H.K i U)))
  apply WilsonPacking.marked_series (fun i => (H.forced i).inventory_ne)
    (fun _ => norm_nonneg _) e (fun _ => norm_nonneg _) y (D := flags R.p.threshold U)
  intro b g
  unfold Coefficient.marked at g ⊢
  split
  next z =>
    refine ⟨gas_exact z,(norm_sum_le _ _).trans ?_⟩
    simp only [norm_mul,norm_prod,Complex.norm_real]
    exact le_rfl
  next z => exact (g (ite_eq_right z)).elim

theorem marked_remote (h : R.activities.KBound R.p w) (a : w ≤ 1)
    (s : P.Format o A R) (r : P.remBound o R κ B)
    (e : ∀ x ∈ flags R.p.threshold U, n*(2*R.p.B+1) < separation o x) :
    ‖∑' b, P.marked R b U‖ ≤ exp (-R.p.supportExponent*n)*(κ*B) := by
  obtain ⟨j,t⟩ := forced_remote s r e
  have y := marked_bound h a j
  exact (norm_tsum_le_tsum_norm y.1).trans (y.2.trans t)

theorem marked_empty (P : Coefficient F c) (R : Rep G c)
    (e : flags R.p.threshold U = ∅) : (∑' b, P.marked R b U) = 0 := by
  suffices z : ∀ b, P.marked R b U = 0 by simp [z]
  intro b
  unfold Coefficient.marked
  split
  next h =>
    have a : b = ∅ := by
      by_contra z
      obtain ⟨i,g⟩ := Finset.nonempty_iff_ne_empty.mpr z
      obtain ⟨x,t⟩ := (R.activities.forced i).inventory_ne
      have u := (gas_exact h).within g t
      rw [e] at u
      exact Finset.notMem_empty _ u
    simp [a]
  next => rfl

theorem allowance_small (A : History G) (m : ℕ) :
    A.levels.clock.forcedAllowance m ≤ 1 := by
  unfold Calendar.forcedAllowance Calendar.monitor
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.gas_bound
#print axioms WilsonPublicCheck.Blocking.marked_bound
#print axioms WilsonPublicCheck.Blocking.marked_remote
#print axioms WilsonPublicCheck.Blocking.marked_empty
#print axioms WilsonPublicCheck.Blocking.allowance_small
