import math.BMNWrapGauge
import math.BMNRing

/-!
# The three separations of the finite four-letter operator
-/
namespace Theory.PlaneWave.Wrapping
noncomputable section
set_option autoImplicit false

open ThreeLoop Equiv
variable {G : Type*} [DecidableEq G] {a b c d : G} {F : PairState G} {u v : ℝ}

namespace Square
variable (s : Square a b c d F u v)
include s

theorem row_1 (β δ η z w r : ℝ) :
    rotations β δ η z w r a b c d F a b = -2*coefficient β δ z w r*(u-v) := by
  simp only [rotations,density,subtracted,around,ch,permute,Pi.sub_apply,swap_apply_def,
    s.ab,s.ac,s.ad,s.bc,s.bd,s.cd,s.ab.symm,s.ac.symm,s.ad.symm,s.bc.symm,s.bd.symm,s.cd.symm,
    s.same b a,s.same c a,s.same d a,s.same c b,s.same d b,s.same d c,s.first,s.next,s.last,
    s.back,s.diag,s.other,ite_true,ite_false,coefficient]
  ring

theorem row_2 (β δ η z w r : ℝ) :
    rotations β δ η z w r a b c d F a c = 4*coefficient β δ z w r*(u-v) := by
  simp only [rotations,density,subtracted,around,ch,permute,Pi.sub_apply,swap_apply_def,
    s.ab,s.ac,s.ad,s.bc,s.bd,s.cd,s.ab.symm,s.ac.symm,s.ad.symm,s.bc.symm,s.bd.symm,s.cd.symm,
    s.same b a,s.same c a,s.same d a,s.same c b,s.same d b,s.same d c,s.first,s.next,s.last,
    s.back,s.diag,s.other,ite_true,ite_false,coefficient]
  ring

theorem row_3 (β δ η z w r : ℝ) :
    rotations β δ η z w r a b c d F a d = -2*coefficient β δ z w r*(u-v) := by
  simp only [rotations,density,subtracted,around,ch,permute,Pi.sub_apply,swap_apply_def,
    s.ab,s.ac,s.ad,s.bc,s.bd,s.cd,s.ab.symm,s.ac.symm,s.ad.symm,s.bc.symm,s.bd.symm,s.cd.symm,
    s.same b a,s.same c a,s.same d a,s.same c b,s.same d b,s.same d c,s.first,s.next,s.last,
    s.back,s.diag,s.other,ite_true,ite_false,coefficient]
  ring

end Square

theorem at_word {f : Line 2} (hf : EvenLine f) (x : Site 2) :
    Square x (x+1) (x+2) (x+3) (word f) (f 0) (f 1) := by
  have p : (1:Site 2) ≠ 0 := by decide
  have q : (2:Site 2) ≠ 0 := by decide
  have r : (3:Site 2) ≠ 0 := by decide
  have h : cyclic f 1 = f 0 := at_span f (Nat.zero_le _)
  have k : cyclic f 2 = f 1 := at_span f (by decide : 1 ≤ 2)
  have m : cyclic f 3 = f 0 := (at_span f (by decide : 2 ≤ 2)).trans (hf 0 (by decide))
  refine ⟨?_,?_,?_,?_,?_,?_,hf.identical,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [word,translate,p,q,r,show (1:Site 2) ≠ 2 by decide,
    show (1:Site 2) ≠ 3 by decide,show (2:Site 2) ≠ 3 by decide,
    show (2:Site 2)-1 = 1 by decide,show (3:Site 2)-2 = 1 by decide,
    show (3:Site 2)-1 = 2 by decide,h,k,m]

end
end Theory.PlaneWave.Wrapping
