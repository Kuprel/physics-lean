import FromAxioms.TimeGram
import FromAxioms.TimeOrder

/-!
# A cut between two adjacent field insertions

Read the left part in reverse order so that both blocks start next
to the cut. Swapping the adjacent slots only changes the first entry
of each block.
-/
namespace FromAxioms
structure OrderCut where
  m : ℕ
  n : ℕ

namespace OrderCut
open Function Finset
open SectionDecay (Times)
noncomputable section
variable (c : OrderCut) {α : Type}

abbrev size := (c.m+1)+(c.n+1)

def l (i : Fin (c.m+1)) : Fin c.size := i.rev.castAdd (c.n+1)
def r (i : Fin (c.n+1)) : Fin c.size := i.natAdd (c.m+1)
def i := c.l 0
def j := c.r 0

theorem l_val (a : Fin (c.m+1)) : (c.l a).val = c.m - a.val := by
  simp only [l,Fin.val_castAdd,Fin.val_rev]
  omega

theorem r_val (a : Fin (c.n+1)) : (c.r a).val = c.m+1+a.val := rfl

theorem i_val : c.i.val = c.m := by simp [i,l_val]
theorem j_val : c.j.val = c.m+1 := by simp [j,r_val]

theorem lt (a : Fin (c.m+1)) (b : Fin (c.n+1)) : c.l a < c.r b := by
  rw [Fin.lt_def,l_val,r_val]
  omega

theorem ne : c.i ≠ c.j := (c.lt 0 0).ne

def flip := Equiv.swap c.i c.j

theorem involution (a : Fin c.size) : c.flip (c.flip a) = a := Equiv.swap_apply_self _ _ _

theorem flip_i : c.flip c.i = c.j := Equiv.swap_apply_left _ _
theorem flip_j : c.flip c.j = c.i := Equiv.swap_apply_right _ _

def left (u : Fin c.size → α) := u ∘ c.l
def right (u : Fin c.size → α) := u ∘ c.r

theorem left_zero (u : Fin c.size → α) : c.left u 0 = u c.i := rfl
theorem right_zero (u : Fin c.size → α) : c.right u 0 = u c.j := rfl

theorem left_flip (u : Fin c.size → α) : c.left (u ∘ c.flip) = update (c.left u) 0 (u c.j) := by
  funext a
  by_cases h : a = 0
  · subst a; rw [left_zero,update_self,comp_apply,flip_i]
  have p : c.l a ≠ c.i := by
    intro e
    have b := congrArg Fin.val e
    rw [l_val,i_val] at b
    exact h (Fin.ext (by rw [Fin.val_zero]; omega))
  rw [update_of_ne h]
  exact congrArg u (Equiv.swap_apply_of_ne_of_ne p (c.lt a 0).ne)

theorem right_flip (u : Fin c.size → α) : c.right (u ∘ c.flip) = update (c.right u) 0 (u c.i) := by
  funext a
  by_cases h : a = 0
  · subst a; rw [right_zero,update_self,comp_apply,flip_j]
  have p : c.r a ≠ c.j := by
    intro e
    have b := congrArg Fin.val e
    rw [r_val,j_val] at b
    exact h (Fin.ext (by rw [Fin.val_zero]; omega))
  rw [update_of_ne h]
  exact congrArg u (Equiv.swap_apply_of_ne_of_ne (c.lt 0 a).ne' p)

theorem pair (u : Fin c.size → α) : TimeGram.pair (c.left u) (c.right u) = u := by
  funext a
  cases a using Fin.addCases with
  | left a => simp [TimeGram.pair,TimeBlocks.reverse,left,l]
  | right a => rw [TimeGram.pair,Fin.append_right]; rfl

theorem left_pair (a : Fin (c.m+1) → α) (b : Fin (c.n+1) → α) :
    c.left (TimeGram.pair a b) = a := by
  funext x
  simp [TimeGram.pair,TimeBlocks.reverse,left,l]

theorem right_pair (a : Fin (c.m+1) → α) (b : Fin (c.n+1) → α) :
    c.right (TimeGram.pair a b) = b := by
  funext x
  rw [right,comp_apply,r,TimeGram.pair,Fin.append_right]

theorem prod (f : Fin c.size → ℝ) :
    (∏ a, f (c.l a)) * (∏ b, f (c.r b)) = ∏ x, f x := by
  rw [Fin.prod_univ_add f]
  exact congrArg (· * (∏ b, f (c.r b)))
    (Equiv.prod_comp Fin.revPerm (fun a : Fin (c.m+1) => f (a.castAdd (c.n+1))))

theorem left_norm (u : Times c.size) : ‖c.left u‖ ≤ ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a => norm_le_pi_norm u (c.l a)

theorem right_norm (u : Times c.size) : ‖c.right u‖ ≤ ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a => norm_le_pi_norm u (c.r a)

def region := TimeOrder.before c.i c.j

theorem measurable : MeasurableSet c.region := TimeOrder.measurable _ _

end
end OrderCut
end FromAxioms
