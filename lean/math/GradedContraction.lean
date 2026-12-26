import Mathlib
import math.Irreducible

/-!
# Graded vacuum contractions

The operator algebra may be the endomorphisms of a common invariant
domain. A free field splits into creation and annihilation parts. Its
graded commutator with an annihilator is a scalar. Only odd-odd swaps
give minus signs. Wick factorization follows from these local relations.
-/
namespace Theory.Diagrams
noncomputable section

variable {F : Type*}

def swap (odd : F → Bool) (f g : F) : ℂ :=
  if odd f && odd g then -1 else 1

def jump (odd : F → Bool) (f : F) (p : List F) : ℂ := (p.map (swap odd f)).prod

theorem jump_next (odd : F → Bool) (f g : F) (p : List F) :
    jump odd f (p++[g]) = jump odd f p * swap odd f g := by simp [jump]

def contract (odd : F → Bool) (c : F → F → ℂ) (W : List F → ℂ) (f : F)
    (p : List F) : List F → ℂ
  | [] => 0
  | g::l => (jump odd f p * c f g) * W (p++l) + contract odd c W f (p++[g]) l

variable {A : Type*} [Ring A] [Algebra ℂ A]

structure Free (F A : Type*) [Ring A] [Algebra ℂ A] where
  odd : F → Bool
  create : F → A
  destroy : F → A
  vacuum : A →ₗ[ℂ] ℂ
  unit : vacuum 1 = 1
  left : ∀ f x, vacuum (create f * x) = 0
  right : ∀ x f, vacuum (x * destroy f) = 0
  c : F → F → ℂ
  relation : ∀ f g, destroy f * (create g + destroy g) =
    c f g • 1 + swap odd f g • ((create g + destroy g) * destroy f)

namespace Free
variable (D : Free F A)

def field (f : F) := D.create f + D.destroy f
def word (x : List F) := (x.map D.field).prod
def expect (x : List F) := D.vacuum (D.word x)

theorem cons (f : F) (l : List F) : D.word (f::l) = D.field f * D.word l := rfl

theorem append (p l : List F) : D.word (p++l) = D.word p * D.word l := by simp [word]

theorem step (f g : F) (p l : List F) :
    D.vacuum (D.word p * (D.destroy f * D.word (g::l))) =
      D.c f g * D.expect (p++l) +
        swap D.odd f g * D.vacuum (D.word (p++[g]) * (D.destroy f * D.word l)) := by
  have h : D.destroy f * D.field g = D.c f g • 1 +
      swap D.odd f g • (D.field g * D.destroy f) := D.relation f g
  rw [cons,← mul_assoc (D.destroy f),h,add_mul,mul_add,smul_mul_assoc,one_mul,
    smul_mul_assoc,mul_smul_comm,mul_smul_comm,map_add,map_smul,map_smul,expect,append,
    append,cons,show D.word [] = 1 from rfl,mul_one]
  simp only [smul_eq_mul,mul_assoc]

theorem slide (f : F) (p l : List F) :
    jump D.odd f p * D.vacuum (D.word p * (D.destroy f * D.word l)) =
      contract D.odd D.c D.expect f p l := by
  induction l generalizing p with
  | nil => rw [show D.word [] = 1 from rfl,mul_one,D.right,mul_zero,contract]
  | cons g l ih =>
    rw [contract,← ih,jump_next,D.step,mul_add,mul_assoc,mul_assoc]

theorem recurrence (f : F) (l : List F) :
    D.expect (f::l) = contract D.odd D.c D.expect f [] l := by
  rw [expect,cons,field,add_mul,map_add,D.left,zero_add,← D.slide,
    show D.word [] = 1 from rfl,one_mul,show jump D.odd f [] = 1 from rfl,one_mul]

theorem contraction (f g : F) : D.expect [f,g] = D.c f g := by
  rw [D.recurrence,contract,contract,add_zero,show jump D.odd f [] = 1 from rfl,one_mul,
    show D.expect ([]++[]) = 1 from D.unit,mul_one]

end Free


end
end Theory.Diagrams
