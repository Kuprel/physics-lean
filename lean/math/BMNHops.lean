import math.BMNExchange
import Mathlib.Tactic.Tauto

/-!
# From the ring of letters to four possible hops
-/
namespace Theory.PlaneWave
noncomputable section
set_option autoImplicit false

open Equiv
variable {G : Type*} [DecidableEq G] [AddCommGroup G]

def changeAt (C : G → ℝ) (q d : G) :=
  if q = d then 0 else C q - C (q-d)

def translate (C : G → ℝ) : PairState G := fun x y => C (y-x)

omit [DecidableEq G] in
theorem translate_identical {C : G → ℝ} (hc : ∀ q, C (-q) = C q) :
    Identical (translate C) := by
  intro x y
  simpa only [translate,neg_sub] using hc (x-y)

def leftMove (F : PairState G) (x y d : G) :=
  if y = x+d then 0 else F x y - F (x+d) y

def rightMove (F : PairState G) (x y d : G) :=
  if x = y+d then 0 else F x y - F x (y+d)

theorem four_moves {a b x y : G} (hab : a ≠ b) (hxy : x ≠ y)
    {F : PairState G} (h : Identical F) :
    bond a b F x y =
    (if x = a then leftMove F x y (b-a) else 0) +
    (if x = b then leftMove F x y (a-b) else 0) +
    (if y = a then rightMove F x y (b-a) else 0) +
    (if y = b then rightMove F x y (a-b) else 0) := by
  have ba := hab.symm
  have yx := hxy.symm
  have ab := h a b
  have classify (u : G) : u = a ∨ u = b ∨ u ≠ a ∧ u ≠ b := by tauto
  have casesX := classify x
  have casesY := classify y
  rcases casesX with A|B|⟨C,D⟩ <;> rcases casesY with E|L|⟨M,N⟩ <;>
    simp_all [bond,permute,swap_apply_def,leftMove,rightMove]

theorem left_change (C : G → ℝ) (x y d : G) :
    leftMove (translate C) x y d = changeAt C (y-x) d := by
  unfold leftMove translate changeAt
  simp only [sub_eq_iff_eq_add',show y-(x+d) = y-x-d by abel]

theorem right_change (C : G → ℝ) (x y d : G) :
    rightMove (translate C) x y d = changeAt C (y-x) (-d) := by
  have e : y-x = -d ↔ x = y+d := by
    rw [eq_neg_iff_add_eq_zero,← add_sub_right_comm,sub_eq_zero,eq_comm]
  unfold rightMove translate changeAt
  simp only [e,sub_neg_eq_add,add_sub_right_comm]

theorem hop_formula [Fintype G] {d : G} (hd : d ≠ 0)
    {C : G → ℝ} (hc : ∀ q, C (-q) = C q) {x y : G} (hxy : x ≠ y) :
    hops d (translate C) x y =
      2 * (changeAt C (y-x) d + changeAt C (y-x) (-d)) := by
  have each (a : G) : bond a (a+d) (translate C) x y =
      (if x = a then changeAt C (y-x) d else 0) +
      (if x-d = a then changeAt C (y-x) (-d) else 0) +
      (if y = a then changeAt C (y-x) (-d) else 0) +
      (if y-d = a then changeAt C (y-x) d else 0) := by
    rw [four_moves (by simp [hd]) hxy (translate_identical hc),add_sub_cancel_left,
      show a-(a+d) = -d by abel,left_change,left_change,right_change,right_change,
      neg_neg]
    simp only [sub_eq_iff_eq_add]
  unfold hops
  simp_rw [each,Finset.sum_add_distrib,Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _)]
  ring

end
end Theory.PlaneWave
