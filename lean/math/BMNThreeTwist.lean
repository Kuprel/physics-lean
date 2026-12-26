import math.BMNThreeChiral
import math.BMNThreeSum

/-!
# The antisymmetric chiral term at all two-particle configurations
-/
namespace Theory.PlaneWave.ThreeLoop
noncomputable section
set_option autoImplicit false

open Equiv Finset
variable {G : Type*} [DecidableEq G]

def localized (a b c d : G) (F : PairState G) (x y : G) :=
  (hit a b x y - hit a d x y - hit b c x y + hit c d x y) *
    (F a c - F a d - F b c + F b d) -
  (hit a c x y - hit a d x y - hit b c x y + hit b d x y) *
    (F a b - F a d - F b c + F c d)

theorem localized_twist {a b c d x y : G} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) (xy : x ≠ y)
    {F : PairState G} (h : Identical F) :
    twist a b c d F x y = localized a b c d F x y := by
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
    | simp only [localized,hit,twist,ch,Pi.sub_apply,permute,swap_apply_def,
        *,true_and,false_and,and_false,ite_false,ite_true]
      ring

variable [AddCommGroup G] [Fintype G]

def twistSum (d : G) (F : PairState G) (x y : G) :=
  ∑ a, twist a (a+d) (a+(d+d)) (a+(d+d+d)) F x y

def diagrams (r : ℝ) (d : G) (F : PairState G) (x y : G) :=
  ∑ a, direct r a (a+d) (a+(d+d)) (a+(d+d+d)) F x y

theorem diagram_sum {d : G} (hd : d ≠ 0) (h₂ : d+d ≠ 0) (h₃ : d+d+d ≠ 0)
    {F : PairState G} (hf : Identical F) (r : ℝ) (x y : G) :
    diagrams r d F x y = sweep d F x y + 2*r*twistSum d F x y := by
  have each (a : G) := direct_local (a := a) (b := a+d) (c := a+(d+d)) (d := a+(d+d+d))
    (by simp [hd]) (by simp [h₂]) (by simp [h₃]) (by simp [hd])
    (by simp [add_assoc,h₂]) hf r x y
  have v : (∑ a, current (a+d) (a+(d+d)) (a+(d+d+d)) F x y) =
      ∑ a, current a (a+d) (a+(d+d)) F x y := by
    have t : (∑ a, current (a+d) (a+d+d) (a+d+(d+d)) F x y) =
        ∑ a, current a (a+d) (a+(d+d)) F x y :=
      Equiv.sum_comp (Equiv.addRight d) (fun a => current a (a+d) (a+(d+d)) F x y)
    simpa only [add_assoc] using t
  simp only [diagrams,each,sum_add_distrib,sum_sub_distrib,v,add_sub_cancel_right,
    ← mul_sum,sweep,twistSum]

end
end Theory.PlaneWave.ThreeLoop
