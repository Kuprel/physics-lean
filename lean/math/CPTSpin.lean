import Mathlib

/-! # Spinor components under a complex boost and a half-turn -/
namespace Theory.CPT
open Complex
open scoped ComplexConjugate Real
noncomputable section

/-- Counts of the two components among the undotted and dotted indices
in a finite tensor product of the defining spin representations. -/
structure Spin where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

namespace Spin
variable (s : Spin)

def left := s.a + s.b
def right := s.c + s.d
def dual : Spin := ⟨s.c,s.d,s.a,s.b⟩
def even : Bool := decide (Even (s.left + s.right))
def grade : ℂ := if s.even then 1 else -1
def factor : ℂ := if s.even then 1 else I
def sign : ℂ := (-1)^s.right
def phase : ℂ := s.factor * s.sign

/-- For real u these are the spin weights of a boost of rapidity 2u
and a π rotation around the third axis. -/
def weight (u : ℂ) :=
  (-I*exp u)^s.a * (I*exp (-u))^s.b * (I*exp u)^s.c * (-I*exp (-u))^s.d

def endpoint := (π : ℂ)/2 * I

theorem analytic : Differentiable ℂ s.weight := by unfold weight; fun_prop

theorem positive : s.weight endpoint = s.sign := by
  have e : exp (-endpoint) = -I := by
    rw [exp_neg,endpoint,exp_pi_div_two_mul_I,inv_I]
  simp [weight,e,show exp endpoint = I from exp_pi_div_two_mul_I,sign,right,pow_add]

theorem negative : s.weight (-endpoint) = (-1)^s.left := by
  have e : exp (-endpoint) = -I := by
    rw [exp_neg,endpoint,exp_pi_div_two_mul_I,inv_I]
  simp [weight,e,show exp endpoint = I from exp_pi_div_two_mul_I,left,pow_add]

theorem grade_sq : s.grade * s.grade = 1 := by unfold grade; split <;> simp
theorem sign_sq : s.sign * s.sign = 1 := by simp [sign,← mul_pow]
theorem parity : (-1 : ℂ)^s.left * s.sign = s.grade := by
  rw [sign,← pow_add,grade,even]
  split
  · apply Even.neg_one_pow
    exact of_decide_eq_true ‹_›
  · exact (Nat.not_even_iff_odd.mp (of_decide_eq_false (Bool.eq_false_iff.mpr ‹_›))).neg_one_pow

theorem other : (-1 : ℂ)^s.left = s.grade * s.sign := by
  rw [← parity, mul_assoc,sign_sq,mul_one]

theorem conjugate : s.dual.phase = conj s.phase := by
  have h : s.dual.even = s.even := by
    change decide (Even (s.right + s.left)) = _
    rw [add_comm]
    rfl
  have k : s.dual.sign = s.grade * s.sign := s.other
  have m : conj s.sign = s.sign := by simp [sign]
  rw [phase,phase,map_mul,m,k]
  unfold factor grade
  rw [h]
  split <;> simp

theorem unit : conj s.phase * s.phase = 1 := by
  rw [phase,map_mul,mul_mul_mul_comm,show conj s.sign = s.sign by simp [sign],
    sign_sq,mul_one]
  unfold factor
  split <;> simp

theorem nonzero : s.phase ≠ 0 := right_ne_zero_of_mul_eq_one s.unit

end Spin

variable {A : Type*}

/-- A species, component and its adjoint need not be distinct. -/
structure Fields (A : Type*) where
  spin : A → Spin
  bar : A → A
  invol : Function.Involutive bar
  dual : ∀ a, spin (bar a) = (spin a).dual

def product {B : Type*} (f : B → ℂ) (w : List B) := (w.map f).prod

@[simp] theorem product_nil (f : A → ℂ) : product f [] = 1 := rfl
@[simp] theorem product_cons (f : A → ℂ) (a : A) (w : List A) :
    product f (a::w) = f a * product f w := rfl
@[simp] theorem product_append (f : A → ℂ) (u w : List A) :
    product f (u++w) = product f u * product f w := by simp [product]
@[simp] theorem product_reverse (f : A → ℂ) (w : List A) :
    product f w.reverse = product f w := by simp [product]

variable (s : A → Spin)

def phase (w : List A) := product (fun a => (s a).phase) w
def grade (w : List A) := product (fun a => (s a).grade) w
def twist (w : List A) := product (fun a => (s a).factor) w
def sign (w : List A) := product (fun a => (s a).sign) w

theorem grade_sq (w : List A) : grade s w * grade s w = 1 := by
  unfold grade
  induction w with
  | nil => simp
  | cons a w h => rw [product_cons,mul_mul_mul_comm,Spin.grade_sq,h,mul_one]

theorem spin_phase (w : List A) : phase s w = twist s w * sign s w := by
  unfold phase twist sign
  induction w with
  | nil => simp
  | cons a w h => rw [product_cons,h,Spin.phase,mul_mul_mul_comm,product_cons,product_cons]

theorem unit_phase (w : List A) : conj (phase s w) * phase s w = 1 := by
  unfold phase
  induction w with
  | nil => simp
  | cons a w h => rw [product_cons,map_mul,mul_mul_mul_comm,Spin.unit,h,mul_one]

theorem alt (w : List A) :
    product (fun a => (-1 : ℂ)^(s a).left) w = grade s w * sign s w := by
  unfold grade sign
  induction w with
  | nil => simp
  | cons a w h => rw [product_cons,h,Spin.other,mul_mul_mul_comm,product_cons,product_cons]

end
end Theory.CPT
