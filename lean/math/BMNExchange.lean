import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# The local planar Hamiltonian on two indistinguishable excitations
-/
namespace Theory.PlaneWave
noncomputable section
set_option autoImplicit false

open Equiv
variable {G : Type*} [DecidableEq G]

abbrev PairState (G : Type*) := G → G → ℝ
def Identical (F : PairState G) := ∀ x y, F x y = F y x

def permute (a b : G) (F : PairState G) : PairState G :=
  fun x y => F (swap a b x) (swap a b y)

def bond (a b : G) (F : PairState G) (x y : G) :=
  F x y - permute a b F x y

/-- Two-loop three-site density. The input is the operator in equation
(3.15) of Loebbert et al., arXiv:1504.06323. -/
def localTwo (a b c : G) (F : PairState G) (x y : G) :=
  -2 * (permute a b (permute b c F) x y + permute b c (permute a b F) x y -
    3*permute a b F x y - 3*permute b c F x y + 4*F x y)

theorem reduce_three {a b c : G} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    {F : PairState G} (h : Identical F) (x y : G) :
    localTwo a b c F x y =
      -4*bond a b F x y - 4*bond b c F x y + 2*bond a c F x y := by
  have classify (u : G) : u = a ∨ u = b ∨ u = c ∨ u ≠ a ∧ u ≠ b ∧ u ≠ c := by
    by_cases A : u = a
    · exact Or.inl A
    by_cases B : u = b
    · exact Or.inr (Or.inl B)
    by_cases C : u = c
    · exact Or.inr (Or.inr (Or.inl C))
    exact Or.inr (Or.inr (Or.inr ⟨A,B,C⟩))
  have ba := hab.symm
  have ca := hac.symm
  have cb := hbc.symm
  have ab := h a b
  have ac := h a c
  have bc := h b c
  have casesX := classify x
  have casesY := classify y
  rcases casesX with A|B|C|⟨D,E,H⟩ <;>
    rcases casesY with I|K|L|⟨M,N,O⟩ <;>
    simp only [localTwo,bond,permute,swap_apply_def, *, ite_true,ite_false] <;> ring


variable [AddCommGroup G] [Fintype G]

def hops (d : G) (F : PairState G) (x y : G) := ∑ a, bond a (a+d) F x y

def oneLoop (d : G) (F : PairState G) (x y : G) :=
  ∑ a, 2*bond a (a+d) F x y

def twoLoop (d : G) (F : PairState G) (x y : G) :=
  ∑ a, localTwo a (a+d) (a+(d+d)) F x y

theorem sum_one (d : G) (F : PairState G) (x y : G) :
    oneLoop d F x y = 2*hops d F x y := by
  rw [oneLoop,hops,Finset.mul_sum]

theorem sum_two {d : G} (hd : d ≠ 0) (h2 : d+d ≠ 0)
    {F : PairState G} (h : Identical F) (x y : G) :
    twoLoop d F x y = -8*hops d F x y + 2*hops (d+d) F x y := by
  have each (a : G) : localTwo a (a+d) (a+(d+d)) F x y =
      -4*bond a (a+d) F x y - 4*bond (a+d) (a+d+d) F x y +
      2*bond a (a+(d+d)) F x y := by
    rw [reduce_three (by simp [hd]) (by simp [hd]) (by simp [h2]) h,add_assoc]
  have reindex : (∑ a, bond (a+d) (a+d+d) F x y) = hops d F x y :=
    Equiv.sum_comp (Equiv.addRight d) (fun a => bond a (a+d) F x y)
  unfold twoLoop
  simp_rw [each,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,reindex]
  unfold hops
  ring

end
end Theory.PlaneWave
