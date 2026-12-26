import math.BMNExchange

/-!
# Reducing the four-site three-loop permutation density
-/
namespace Theory.PlaneWave.ThreeLoop
noncomputable section
set_option autoImplicit false

open Equiv

variable {G : Type*} [DecidableEq G]

/-- Eight times H₄ from Table 1 of Beisert, Dippel and Staudacher
(arXiv:hep-th/0405001), in powers of λ/(16π²). -/
def localThree (a b c d : G) (F : PairState G) (x y : G) :=
  60*F x y - 104*permute a b F x y + 4*permute a b (permute c d F) x y +
    24*(permute a b (permute b c F) x y + permute b c (permute a b F) x y) -
    4*(permute a b (permute b c (permute c d F)) x y +
      permute c d (permute b c (permute a b F)) x y)

def hit (a b x y : G) : ℝ :=
  (if x = a ∧ y = b then 1 else 0) + (if x = b ∧ y = a then 1 else 0)

def contact (a b c d : G) (F : PairState G) (x y : G) :=
  (hit a b x y + hit c d x y) * (4*(F a c + F b d - F a d - F b c)) +
  (hit a c x y + hit b d x y) * (4*(F a b + F c d - F a c - F b d)) +
  (hit a d x y + hit b c x y) * (4*(F a d + F b c - F a b - F c d))

def reduced (a b c d : G) (F : PairState G) (x y : G) :=
  80*bond a b F x y - 24*bond a c F x y + 4*bond a d F x y -
    20*bond b c F x y + contact a b c d F x y

theorem reduce_four {a b c d x y : G} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) (xy : x ≠ y)
    {F : PairState G} (h : Identical F) :
    localThree a b c d F x y = reduced a b c d F x y := by
  have classify (u : G) : u = a ∨ u = b ∨ u = c ∨ u = d ∨ u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ u ≠ d := by
    by_cases ha : u = a
    · exact Or.inl ha
    by_cases hb : u = b
    · exact Or.inr (Or.inl hb)
    by_cases hc : u = c
    · exact Or.inr (Or.inr (Or.inl hc))
    by_cases hd : u = d
    · exact Or.inr (Or.inr (Or.inr (Or.inl hd)))
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ha,hb,hc,hd⟩)))
  have ba := ab.symm
  have ca := ac.symm
  have da := ad.symm
  have cb := bc.symm
  have db := bd.symm
  have dc := cd.symm
  have u := h b a
  have v := h c a
  have w := h d a
  have r := h c b
  have s := h d b
  have t := h d c
  rcases classify x with rfl|rfl|rfl|rfl|⟨xa,xb,xc,xd⟩ <;>
    rcases classify y with rfl|rfl|rfl|rfl|⟨ya,yb,yc,yd⟩ <;>
    first
    | exact (xy rfl).elim
    | simp only [localThree,reduced,bond,contact,hit,permute,swap_apply_def,
        *,true_and,false_and,and_false,ite_false,ite_true]
      ring

end
end Theory.PlaneWave.ThreeLoop
