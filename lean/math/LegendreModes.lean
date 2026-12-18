import math.AngularFrame

/-!
# Raising the degree of a Legendre mode

Compute each polynomial and its first two derivatives together.
The derivative identities and the eigenvalue equation propagate
algebraically. The resulting polynomials have the usual three-term
recurrence used in the integer verifier.
-/
namespace Theory.TangentScore
open GrothendieckThree Filter Topology
noncomputable section

def jet : ℕ → ℝ → ℝ × ℝ × ℝ
  | 0 => fun _ => (1,0,0)
  | n+1 => fun t =>
    let a := jet n t
    (t*a.1 + (t^2-1)*a.2.1/((n:ℝ)+1),
      ((n:ℝ)+1)*a.1 + t*a.2.1, ((n:ℝ)+2)*a.2.1 + t*a.2.2)

def P (n : ℕ) (t : ℝ) := (jet n t).1
def Q (n : ℕ) (t : ℝ) := (jet n t).2.1
def R (n : ℕ) (t : ℝ) := (jet n t).2.2

theorem nextP (n : ℕ) (t : ℝ) :
    P (n+1) t = t*P n t + (t^2-1)*Q n t/((n:ℝ)+1) := rfl

theorem nextQ (n : ℕ) (t : ℝ) :
    Q (n+1) t = ((n:ℝ)+1)*P n t + t*Q n t := rfl

theorem nextR (n : ℕ) (t : ℝ) :
    R (n+1) t = ((n:ℝ)+2)*Q n t + t*R n t := rfl

@[simp] theorem oneP (n : ℕ) : P n 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [nextP,ih]

theorem equation (n : ℕ) (t : ℝ) :
    (t^2-1)*R n t + 2*t*Q n t = (n:ℝ)*(n+1)*P n t := by
  induction n with
  | zero => simp [Q,R,jet]
  | succ n ih =>
    rw [nextR,nextP,nextQ,Nat.cast_succ]
    field_simp
    linear_combination t * ih

theorem derivatives (n : ℕ) (t : ℝ) :
    HasDerivAt (P n) (Q n t) t ∧ HasDerivAt (Q n) (R n t) t := by
  induction n with
  | zero => exact ⟨hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  | succ n ih =>
    have f := hasDerivAt_id' t
    constructor
    · have d := (f.fun_mul ih.1).fun_add
        ((((f.pow 2).sub_const 1).fun_mul ih.2).div_const ((n:ℝ)+1))
      rw [nextQ]
      convert d using 1 <;> try rfl
      simp only [Pi.pow_apply]
      field_simp
      linear_combination -equation n t
    have d := (ih.1.const_mul ((n:ℝ)+1)).fun_add (f.fun_mul ih.2)
    rw [nextR]
    convert d using 1 <;> try rfl
    ring

theorem legendre (n : ℕ) (hn : 0 < n) :
    Zonal (P n) (Q n) (R n) ((n:ℝ)*(n+1)) :=
  ⟨oneP n,by positivity,fun t => (derivatives n t).1,fun t => (derivatives n t).2,equation n⟩

@[simp] theorem zeroP (t : ℝ) : P 0 t = 1 := rfl

@[simp] theorem linearP (t : ℝ) : P 1 t = t := by simp [P,jet]

theorem recurrence (n : ℕ) (t : ℝ) :
    ((n:ℝ)+2)*P (n+2) t = (2*(n:ℝ)+3)*t*P (n+1) t - ((n:ℝ)+1)*P n t := by
  rw [nextP (n+1),nextP n,nextQ,Nat.cast_succ]
  field_simp
  ring
end
end Theory.TangentScore
