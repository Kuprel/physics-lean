import math.BMNThreeDensity

/-!
# The three-loop chiral density from the superspace calculation
-/
namespace Theory.PlaneWave.ThreeLoop
noncomputable section
set_option autoImplicit false

open Equiv
variable {G : Type*} [DecidableEq G]

def ch (a b : G) (F : PairState G) : PairState G := permute a b F - F

def twist (a b c d : G) (F : PairState G) (x y : G) :=
  ch b c (ch a b (ch c d F)) x y - ch a b (ch c d (ch b c F)) x y

/-- Eq. (6.14) of Sieg, arXiv:1008.3351, at r = 1.
Varying r changes the coefficient of the antisymmetric term. -/
def direct (r : ℝ) (a b c d : G) (F : PairState G) (x y : G) :=
  -4*(ch a b (ch b c (ch c d F)) x y + ch c d (ch b c (ch a b F)) x y) +
    2*r*twist a b c d F x y - 4*ch a b (ch c d F) x y +
    16*(ch a b (ch b c F) x y + ch b c (ch a b F) x y) - 16*ch a b F x y -
    4*(ch a b (ch b c (ch a b F)) x y + ch b c (ch a b (ch b c F)) x y)

theorem braid_ch {a b c : G} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {F : PairState G} (h : Identical F) (x y : G) :
    ch a b (ch b c (ch a b F)) x y = ch a b F x y := by
  have classify (u : G) : u = a ∨ u = b ∨ u = c ∨ u ≠ a ∧ u ≠ b ∧ u ≠ c := by
    by_cases A : u = a
    · exact Or.inl A
    by_cases B : u = b
    · exact Or.inr (Or.inl B)
    by_cases C : u = c
    · exact Or.inr (Or.inr (Or.inl C))
    exact Or.inr (Or.inr (Or.inr ⟨A,B,C⟩))
  have ba := ab.symm
  have ca := ac.symm
  have cb := bc.symm
  have u := h a b
  have v := h a c
  have w := h b c
  rcases classify x with rfl|rfl|rfl|⟨xa,xb,xc⟩ <;>
    rcases classify y with rfl|rfl|rfl|⟨ya,yb,yc⟩ <;>
    simp only [ch,Pi.sub_apply,permute,swap_apply_def, *,ite_true,ite_false] <;> ring

theorem ch_comm (a b : G) : ch a b = ch b a := by
  funext F x y
  simp only [ch,Pi.sub_apply,permute,swap_comm a b]

theorem apart_swap {a b c d : G} (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (F : PairState G) (x y : G) :
    permute c d (permute a b F) x y = permute a b (permute c d F) x y := by
  have eq (z : G) : swap a b (swap c d z) = swap c d (swap a b z) := by
    by_cases i : z = a
    · simp [i,swap_apply_of_ne_of_ne ac ad,swap_apply_of_ne_of_ne bc bd]
    by_cases j : z = b
    · simp [j,swap_apply_of_ne_of_ne ac ad,swap_apply_of_ne_of_ne bc bd]
    by_cases k : z = c
    · simp [k,swap_apply_of_ne_of_ne ac.symm bc.symm,swap_apply_of_ne_of_ne ad.symm bd.symm]
    by_cases l : z = d
    · simp [l,swap_apply_of_ne_of_ne ac.symm bc.symm,swap_apply_of_ne_of_ne ad.symm bd.symm]
    rw [swap_apply_of_ne_of_ne i j,swap_apply_of_ne_of_ne k l,swap_apply_of_ne_of_ne i j]
  exact congrArg₂ F (eq x) (eq y)


def current (a b c : G) (F : PairState G) (x y : G) :=
  48*permute a b F x y + 4*permute b c F x y -
    4*(permute a b (permute b c F) x y + permute b c (permute a b F) x y)

theorem direct_local {a b c d : G} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) {F : PairState G} (hf : Identical F) (r : ℝ) (x y : G) :
    direct r a b c d F x y = localThree a b c d F x y + 2*r*twist a b c d F x y +
      current a b c F x y - current b c d F x y := by
  have e := braid_ch bc.symm ac.symm ab.symm hf x y
  rw [ch_comm c b,ch_comm b a] at e
  rw [direct,braid_ch ab ac bc hf,e]
  have s := apart_swap ac ad bc bd F x y
  simp only [ch,Pi.sub_apply,permute,localThree,current] at s ⊢
  linear_combination 4*s

end
end Theory.PlaneWave.ThreeLoop
