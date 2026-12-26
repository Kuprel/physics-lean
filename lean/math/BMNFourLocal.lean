import math.BMNFourDensity

/-!
# The local five-site identity, including hits on both impurities
-/
namespace Theory.PlaneWave.FourLoop
noncomputable section
set_option autoImplicit false

open ThreeLoop Equiv
variable {G : Type*} [DecidableEq G] {a b c d e x y : G} {F : PairState G}

omit [DecidableEq G] in
theorem cases_five (x a b c d e : G) :
    x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e ∨ x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d ∧ x ≠ e := by
  by_cases h : x = a
  · exact .inl h
  by_cases k : x = b
  · exact .inr (.inl k)
  by_cases l : x = c
  · exact .inr (.inr (.inl l))
  by_cases m : x = d
  · exact .inr (.inr (.inr (.inl m)))
  by_cases n : x = e
  · exact .inr (.inr (.inr (.inr (.inl n))))
  exact .inr (.inr (.inr (.inr (.inr ⟨h,k,l,m,n⟩))))

local macro "five_sites" h:ident a:ident b:ident c:ident d:ident e:ident : tactic =>
  `(tactic| (
    simp only [Reduced,density,travel,collide,bond,hit,ch,Pi.sub_apply,permute,
      swap_apply_def,($h).ab,($h).ac,($h).ad,($h).ae,($h).bc,($h).bd,($h).be,($h).cd,($h).ce,($h).de,
      ($h).ab.symm,($h).ac.symm,($h).ad.symm,($h).ae.symm,($h).bc.symm,($h).bd.symm,($h).be.symm,
      ($h).cd.symm,($h).ce.symm,($h).de.symm,
      ($h).same $b $a,($h).same $c $a,($h).same $d $a,($h).same $e $a,($h).same $c $b,
      ($h).same $d $b,($h).same $e $b,($h).same $d $c,($h).same $e $c,($h).same $e $d,
      ($h).one,($h).two,($h).three,($h).next,($h).near,($h).last, *,
      true_and,false_and,and_false,ite_true,ite_false,zero_mul,one_mul,add_zero,zero_add,sub_self]
    ring))

theorem row_a (h : Five a b c d e F) (β δ : ℝ) (xy : a ≠ y) :
    Reduced β δ a b c d e F a y := by
  rcases cases_five y a b c d e with u|u|u|u|u|⟨ya,yb,yc,yd,ye⟩
  all_goals try subst y
  all_goals first | exact (xy rfl).elim | five_sites h a b c d e

theorem row_b (h : Five a b c d e F) (β δ : ℝ) (xy : b ≠ y) :
    Reduced β δ a b c d e F b y := by
  rcases cases_five y a b c d e with u|u|u|u|u|⟨ya,yb,yc,yd,ye⟩
  all_goals try subst y
  all_goals first | exact (xy rfl).elim | five_sites h a b c d e

theorem row_c (h : Five a b c d e F) (β δ : ℝ) (xy : c ≠ y) :
    Reduced β δ a b c d e F c y := by
  rcases cases_five y a b c d e with u|u|u|u|u|⟨ya,yb,yc,yd,ye⟩
  all_goals try subst y
  all_goals first | exact (xy rfl).elim | five_sites h a b c d e

theorem row_d (h : Five a b c d e F) (β δ : ℝ) (xy : d ≠ y) :
    Reduced β δ a b c d e F d y := by
  rcases cases_five y a b c d e with u|u|u|u|u|⟨ya,yb,yc,yd,ye⟩
  all_goals try subst y
  all_goals first | exact (xy rfl).elim | five_sites h a b c d e

theorem row_e (h : Five a b c d e F) (β δ : ℝ) (xy : e ≠ y) :
    Reduced β δ a b c d e F e y := by
  rcases cases_five y a b c d e with u|u|u|u|u|⟨ya,yb,yc,yd,ye⟩
  all_goals try subst y
  all_goals first | exact (xy rfl).elim | five_sites h a b c d e

theorem row_outside (h : Five a b c d e F) (β δ : ℝ)
    (xa : x ≠ a) (xb : x ≠ b) (xc : x ≠ c) (xd : x ≠ d) (xe : x ≠ e) :
    Reduced β δ a b c d e F x y := by
  rcases cases_five y a b c d e with u|u|u|u|u|⟨ya,yb,yc,yd,ye⟩
  all_goals try subst y
  all_goals five_sites h a b c d e

theorem Five.reduce (h : Five a b c d e F) (β δ : ℝ) (xy : x ≠ y) :
    Reduced β δ a b c d e F x y := by
  rcases cases_five x a b c d e with rfl|rfl|rfl|rfl|rfl|⟨xa,xb,xc,xd,xe⟩
  · exact row_a h β δ xy
  · exact row_b h β δ xy
  · exact row_c h β δ xy
  · exact row_d h β δ xy
  · exact row_e h β δ xy
  exact row_outside h β δ xa xb xc xd xe

end
end Theory.PlaneWave.FourLoop
