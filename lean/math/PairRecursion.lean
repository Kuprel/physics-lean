import math.PairCount

/-!
# The pair recursion for every contraction kernel

Remove the first incoming pair. Its two legs either hit one vertex
or hit two vertices. In the second case join the two unused legs into
a new pair. Each such reconnection carries one inverse colour power.
-/
namespace Theory.PairRemoval
noncomputable section
set_option autoImplicit false
open Equiv SingletMinor SingletLoops SingletClusters
open scoped InnerProductSpace

variable {H : Type} {k : ℕ} (x y : More k → H)

def remove : Slots k → H := x ∘ up

def survivor (a : More k) : Slots k → H := y ∘ move a ∘ up

def connect (a : More k) (j : Slots k) : Slots k → H :=
  fun i => y (move a (if i = j then (0,1) else up i))

variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def closeValue (a : More k) := ⟪x (0,0),y a⟫_ℂ * ⟪x (0,1),y (move a (0,1))⟫_ℂ

def tieValue (a : More k) (j : Slots k) :=
  ⟪x (0,0),y a⟫_ℂ * ⟪x (0,1),y (move a (up j))⟫_ℂ

theorem close_value (a : More k) (u : Wick k) :
    value (propagator x y) (peel k (a,none,u)) =
      closeValue x y a * value (propagator (remove x) (survivor y a)) u := by
  rw [value,product,head,second,closeValue,value,mul_assoc]
  simp only [closed]
  rfl

theorem tie_value (a : More k) (j : Slots k) (u : Wick k) :
    value (propagator x y) (peel k (a,some j,u)) =
      tieValue x y a j * value (propagator (remove x) (connect y a j)) u := by
  rw [value,product,head,second,tieValue,value,mul_assoc]
  simp only [open_edge]
  rfl

theorem recursion (t : ℂ) :
    series x y t =
      ∑ a : More k, (closeValue x y a * series (remove x) (survivor y a) t +
        ∑ j : Slots k, t * tieValue x y a j * series (remove x) (connect y a j) t) := by
  rw [series,← Equiv.sum_comp (peel k),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type,Fintype.sum_option]
  congr 1
  · rw [series,Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [close_value,close_deficit]
    ring
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [series,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [tie_value,tie_deficit,pow_succ]
  ring

end
end Theory.PairRemoval
