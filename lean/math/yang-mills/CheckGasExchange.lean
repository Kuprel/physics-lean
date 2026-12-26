import CheckGas
import math.WilsonGasExchange

/-!
# Exponential cancellation for two Wilson insertions at a common point

Cross multiplication lets us sum the signed forced families without
assuming a lower bound for either of the two partition functions.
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

def footprint (H : Activities G c) (i : ℕ) := (H.forced i).support

def work (H : Activities G c) (p : BudgetPoint) (i : ℕ) :=
  coverNumber p.B (footprint H i)

def charge (H : Activities G c) (U : Config G c) (i : ℕ) := (H.K i U : ℂ)

theorem ordinary_id (H : Activities G c) (p : BudgetPoint) (U : Config G c) :
    (H.gas p U : ℂ) = ∑' b, ordinary (footprint H) (inventory H) (flags p.threshold U)
      (charge H U) b := by
  rw [Activities.gas,Complex.ofReal_tsum]
  apply tsum_congr
  intro b
  unfold Activities.gasOccurrence ordinary
  have e : H.admissible p U b ↔ Covers (footprint H) (inventory H) (flags p.threshold U) b :=
    Iff.rfl
  by_cases y : H.admissible p U b
  · rw [ite_eq_left y,ite_eq_left (e.mp y),Complex.ofReal_prod]
    rfl
  rw [ite_eq_right y,ite_eq_right (mt e.mpr y),Complex.ofReal_zero]

theorem charge_paid (h : H.KBound p w) (a : w ≤ 1) (U : Config G c) :
    Paid (inventory H) (bill (work H p) p.supportExponent (charge H U)) := by
  apply gas_paid h a U
  intro i
  simp [bill,work,footprint,charge,loadAt,BudgetPoint.mass]

theorem forced_weight (r : P.remBound o R κ B) (U : Config G c) :
    Weighted (work R.activities R.p) R.p.supportExponent (κ*B) (fun i => P.forced i U) := by
  obtain ⟨a,b,z,_,t,k,_,⟨w,h,d⟩⟩ := r
  have v (i) : bill (work R.activities R.p) R.p.supportExponent
      (fun i => P.forced i U) i ≤ R.p.mass (R.activities.forced i).support (w i) :=
    mul_le_mul_of_nonneg_left ((d i).2 U) (exp_pos _).le
  have q := Summable.of_nonneg_of_le (fun _ => mul_nonneg (exp_pos _).le (norm_nonneg _)) v h.2.1
  exact ⟨q,(q.tsum_le_tsum v h.2.1).trans
    (h.2.2.trans (mul_le_mul_of_nonneg_left (by linarith) k.le))⟩

theorem agree_inside {M : ℕ} (e : Agrees (around o M n) U V)
    (l : X.Nonempty) (t : ∀ x ∈ X, separation o x < n*(2*M+1)) :
    Agrees (inspected X) U V := by
  apply agrees_mono e
  obtain ⟨x,hx⟩ := l
  have q := t x hx
  have v : ∀ x ∈ X, separation o x ≤ n*(2*M+1)-1 := fun x b => by
    have := t x b
    omega
  intro y hy
  have := inspect_radius v y hy
  change separation o y ≤ n*(2*M+1)
  omega

theorem marked_exchange (h : R.activities.KBound R.p w) (a : w ≤ 1)
    (f : R.activities.ForcedFamily R.p) (s : P.Format o A R) (r : P.remBound o R κ B)
    (e : Agrees (around o R.p.B n) U V) :
    ‖(∑' b, P.marked R b U) * (R.activities.gas R.p V : ℂ) -
      (R.activities.gas R.p U : ℂ) * (∑' b, P.marked R b V)‖ ≤
        exp (-R.p.supportExponent*n) * (κ*B + κ*B) := by
  let H := R.activities
  let S := footprint H
  have m (i) : inventory H i ⊆ S i := (H.forced i).inventory_sup
  have d (i) : (inventory H i).Nonempty := (H.forced i).inventory_ne
  rw [ordinary_id,ordinary_id]
  apply gas_difference (ρ := separation o) (R := 2*R.p.B+1) m d (charge_paid h a U)
    (charge_paid h a V) (forced_weight r U) (forced_weight r V)
    R.p.exponent_pos.le (by omega)
  · intro i x hx y hy
    exact (separation_triangle o x y).trans (Nat.add_le_add_left
      ((Nat.le_succ _).trans (cover_span R.p.B hx hy)) _)
  · intro x u
    have q := agree_inside e (Finset.singleton_nonempty x) (by simpa using u)
    have z := flags_agree R.p.threshold U V {x} q
    simpa only [Finset.mem_inter,Finset.mem_singleton,true_and] using
      (show x ∈ ({x} : Support c) ∩ flags R.p.threshold U ↔
        x ∈ ({x} : Support c) ∩ flags R.p.threshold V by rw [z])
  · intro i b
    have y := agree_inside e ((d i).mono (m i)) b
    exact ⟨congrArg Complex.ofReal (UsesFinal.allReads _ _ _ (f.reads i) U V y),
      UsesFinal.allReads _ _ _ (s.supported i) U V y⟩
  intro i t
  have z : P.forced i = 0 := by
    by_contra u
    simpa [separation_self] using t o (s.carried i u)
  rw [z]
  exact ⟨rfl,rfl⟩

end Blocking

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.Blocking.ordinary_id
#print axioms WilsonPublicCheck.Blocking.charge_paid
#print axioms WilsonPublicCheck.Blocking.forced_weight
#print axioms WilsonPublicCheck.Blocking.marked_exchange
