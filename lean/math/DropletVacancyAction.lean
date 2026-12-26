import math.DropletVacancy
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.LinearCombination

/-!
# How a derivative moves the missing orbital

Use the negative of the position coordinate for the hole phase.
The monomial of degree m represents the functional extracting
coefficient m with the full-plane factorial weight.
-/
namespace Theory.Droplet.Vacancy
noncomputable section
set_option autoImplicit false
open Matrix Finset Polynomial

def lower (N q : ℕ) : Operator N := Matrix.of fun i j =>
  if j.val = i.val + q then (j.val.descFactorial q:ℂ) else 0

def state (N m : ℕ) : Hole N :=
  if h : m ≤ N then ((-1:ℂ)^m * m.factorial) • cofactor 1 ⟨m,Nat.lt_succ_of_le h⟩ else 0

def jump (N q : ℕ) := collective (lower N q)

variable {N q m : ℕ}

theorem state_apply (h : m ≤ N) (v : Orbital N) :
    state N m v = (-1:ℂ)^m * m.factorial * v ⟨m,Nat.lt_succ_of_le h⟩ := by
  rw [state,dite_eq_left h,LinearMap.smul_apply,cofactor_one,smul_eq_mul]

theorem outside (h : N < m) : state N m = 0 := by rw [state,dite_eq_right h.not_ge]

theorem lower_apply (q : ℕ) (v : Orbital N) (i : Level N) :
    (lower N q *ᵥ v) i = if h : i.val+q ≤ N then
      ((i.val+q).descFactorial q:ℂ) * v ⟨i.val+q,Nat.lt_succ_of_le h⟩ else 0 := by
  rw [mulVec,dotProduct]
  split
  next h =>
    rw [sum_eq_single_of_mem (⟨i.val+q,Nat.lt_succ_of_le h⟩ : Level N) (mem_univ _)]
    · simp [lower]
    intro j _ d
    simp [lower,show j.val ≠ i.val+q from fun e => d (Fin.ext e)]
  next h =>
    exact sum_eq_zero fun j _ => by simp [lower,show j.val ≠ i.val+q by omega]

theorem derivative_action {p : ℂ[X]} (h : p.natDegree ≤ N) (q : ℕ) (i : Level N) :
    (lower N q *ᵥ fun j => p.coeff j.val) i = (derivative^[q] p).coeff i.val := by
  rw [lower_apply,coeff_iterate_derivative,nsmul_eq_mul]
  split
  · rfl
  next d => rw [coeff_eq_zero_of_natDegree_lt (by omega),mul_zero]

theorem trace_lower (N : ℕ) (d : 0 < q) : trace (lower N q) = 0 := by
  simp [Matrix.trace,Matrix.diag,lower,d.ne']

theorem pull (N m q : ℕ) (v : Orbital N) :
    state N m (lower N q *ᵥ v) = (-1:ℂ)^q * state N (m+q) v := by
  by_cases h : m ≤ N
  · rw [state_apply h,lower_apply]
    by_cases b : m+q ≤ N
    · rw [dite_eq_left b,state_apply b,pow_add]
      have e : (m.factorial:ℂ) * (m+q).descFactorial q = (↑(m+q).factorial:ℂ) := by
        exact_mod_cast (show m.factorial * (m+q).descFactorial q = (m+q).factorial by
          simpa using Nat.factorial_mul_descFactorial (show q ≤ m+q by omega))
      rw [← e]
      have t : (-1:ℂ)^q * (-1)^q = 1 := by rw [← mul_pow]; simp
      linear_combination -((-1:ℂ)^m * m.factorial * (m+q).descFactorial q *
        v ⟨m+q,Nat.lt_succ_of_le b⟩) * t
    rw [dite_eq_right b,outside (by omega : N < m+q)]
    simp
  rw [outside (not_le.mp h),outside (by omega : N < m+q)]
  simp

theorem jump_state (N m : ℕ) (d : 0 < q) :
    jump N q (state N m) = (-(-1:ℂ)^q) • state N (m+q) := by
  apply LinearMap.ext
  intro v
  rw [jump,collective_apply,trace_lower N d,pull,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem jump_one (N m : ℕ) : jump N 1 (state N m) = state N (m+1) := by
  simp [jump_state N m one_pos]

theorem jump_zero (N : ℕ) (v : Hole N) : jump N 0 v = (N:ℂ) • v := by
  have e : lower N 0 = 1 := by
    ext i j
    simp [lower,Matrix.one_apply,Fin.ext_iff,eq_comm]
  apply LinearMap.ext
  intro x
  rw [jump,e,collective_apply,trace_one,one_mulVec,LinearMap.smul_apply,smul_eq_mul]
  simp only [Level,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  ring

theorem shift_state (N m r : ℕ) : (jump N 1 ^ r) (state N m) = state N (m+r) := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ',mul_apply_eq_comp,ih,jump_one,Nat.add_assoc]

end
end Theory.Droplet.Vacancy
