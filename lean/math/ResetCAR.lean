import Mathlib
import math.Irreducible

/-!
# Deterministically emptying or filling one fermionic mode

In the Heisenberg picture the reset has Kraus operators a and aa†
for an empty output, a† and a†a for a filled output. Both outcomes
are retained. Odd Kraus operators can exchange a fermion with an
auxiliary mode. The dual channels preserve all products of two
orthogonal-mode fields and kill their cross terms with this mode.
-/
namespace Theory.LocalReset
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

variable {A : Type*} [Ring A] [StarRing A] {a : A}

structure Mode (a : A) : Prop where
  square : a*a = 0
  car : a*star a + star a*a = 1

def erase (a X : A) := a*star a * X * (a*star a) + star a * X * a

def reset (a : A) (b : Bool) := if b then erase (star a) else erase a

def apart (a X : A) := a*X = -(X*a) ∧ star a*X = -(X*star a)

namespace Mode
variable (h : Mode a)
include h

theorem dual : Mode (star a) where
  square := by rw [← star_mul,h.square,star_zero]
  car := by rw [star_star,add_comm,h.car]

theorem sandwich : a*star a*a = a := by
  rw [eq_sub_of_add_eq h.car,sub_mul,mul_assoc (star a),h.square,mul_zero,one_mul,sub_zero]

theorem complete : star (a*star a) * (a*star a) + star a*a = 1 := by
  rw [star_mul,star_star,← mul_assoc,h.sandwich,h.car]

theorem keep : erase a 1 = 1 := by
  rw [erase,mul_one,mul_one,← mul_assoc,h.sandwich,h.car]

theorem occupied : erase a (star a*a) = 0 := by
  simp only [erase,← mul_assoc]
  rw [mul_assoc a (star a) (star a),h.dual.square]
  simp

theorem bit (b : Bool) :
    reset a b (star a*a) = if b then 1 else 0 := by
  cases b
  · exact h.occupied
  · change erase (star a) (star a*a) = 1
    have he := h.dual.sandwich
    rw [star_star] at he
    simp only [erase,star_star,← mul_assoc,he,h.sandwich]
    rw [add_comm,h.car]

omit h in
theorem preserve_aux (X Y : A) (hx : apart a X) (hy : apart a Y) :
    a*(X*Y) = X*Y*a ∧ star a*(X*Y) = X*Y*star a := by
  constructor
  · rw [← mul_assoc,hx.1,neg_mul,mul_assoc X,hy.1,mul_neg,neg_neg,mul_assoc]
  · rw [← mul_assoc,hx.2,neg_mul,mul_assoc X,hy.2,mul_neg,neg_neg,mul_assoc]

theorem preserve (Z : A) (hx : a*Z = Z*a) (hy : star a*Z = Z*star a) :
    erase a Z = Z := by
  rw [erase,mul_assoc a (star a) Z,hy,← mul_assoc a Z,hx]
  simp only [← mul_assoc]
  rw [mul_assoc Z a (star a),mul_assoc Z (a*star a) a,h.sandwich,
    mul_assoc Z a (star a),mul_assoc Z (star a) a,← mul_add,h.car,mul_one]

theorem cross (X : A) (hx : apart a X) :
    erase a (X*a) = 0 ∧ erase a (X*star a) = 0 := by
  constructor
  · simp only [erase,← mul_assoc]
    simp only [mul_assoc,h.square,mul_zero,zero_mul,add_zero]
  · rw [erase,mul_assoc a (star a),← mul_assoc (star a) X,hx.2,neg_mul,mul_assoc X,
      h.dual.square]
    simp

theorem unital (b : Bool) : reset a b 1 = 1 := by
  cases b
  · exact h.keep
  · exact h.dual.keep

omit h in
theorem flip {X : A} (hx : apart a X) : apart (star a) X := by
  simpa only [apart,star_star,and_comm] using hx

theorem mixed (b : Bool) (X Y : A) (hx : apart a X) (hy : apart a Y) :
    reset a b (X*Y) = X*Y ∧ reset a b (X*a) = 0 ∧ reset a b (star a*Y) = 0 := by
  obtain ⟨hf,hg⟩ := preserve_aux X Y hx hy
  have hm : ∀ Z : A, reset a b (-Z) = -reset a b Z := by
    intro Z
    cases b <;> simp [reset,erase,add_comm]
  rw [hy.2,hm]
  cases b
  · exact ⟨h.preserve _ hf hg,(h.cross X hx).1,by simpa only [neg_eq_zero] using! (h.cross Y hy).2⟩
  · have hx' := (h.dual.cross X (flip hx)).2
    rw [star_star] at hx'
    exact ⟨h.dual.preserve _ hg (by rwa [star_star]),hx',
      by simpa only [neg_eq_zero] using! (h.dual.cross Y (flip hy)).1⟩

variable [Algebra ℂ A]

/-- The Heisenberg two-point function keeps the compression to
the orthogonal complement and adds b times the mode projector. -/
theorem covariance (b : Bool) (X Y : A) (hx : apart a X) (hy : apart a Y) (u v : ℂ) :
    reset a b ((X + u • star a)*(Y + v • a)) =
      X*Y + (u*v) • (if b then (1:A) else 0) := by
  have h₁ (Z W : A) : reset a b (Z+W) = reset a b Z + reset a b W := by
    cases b <;> simp [reset,erase,mul_add,add_mul] <;> abel
  have h₂ (r : ℂ) (Z : A) : reset a b (r • Z) = r • reset a b Z := by
    cases b <;> simp [reset,erase,smul_add]
  obtain ⟨hp,hq,hr⟩ := h.mixed b X Y hx hy
  rw [add_mul,mul_add,mul_add,mul_smul_comm,smul_mul_assoc,smul_mul_smul_comm,
    h₁,h₁,h₁,h₂,h₂,h₂,h.bit,hp,hq,hr,smul_zero,smul_zero,add_zero,zero_add]
end Mode


end
end Theory.LocalReset
