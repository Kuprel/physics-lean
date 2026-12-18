import math.OrderedPairings
import math.VacuumExponential

/-!
# The full ordered Gaussian source series

At degree n, sum over all choices of n pulses, keeping multiplicities,
then put the field labels into pulse order. Wick contraction reduces the
coefficient at n + 2 to the one at n. Summing, with the factorial
denominators, gives an exponential of the ordered two-point kernel.
-/

namespace Theory.OrderedPairings
noncomputable section
open FreeField

variable {I T : Type*} [Fintype I] (z : I → ℂ)

/-- The coefficient before division by n factorial. -/
def power : ℕ → (List I → ℂ) → ℂ
  | 0, W => W []
  | n+1, W => ∑ i, z i * power n (fun l => W (i :: l))

theorem power_add (n : ℕ) (u v : List I → ℂ) :
    power z n (fun l => u l + v l) = power z n u + power z n v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih =>
    rw [power,power,power,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ih (fun l => u (i :: l)) (fun l => v (i :: l)),mul_add]

theorem power_mul (n : ℕ) (c : ℂ) (u : List I → ℂ) :
    power z n (fun l => c * u l) = c * power z n u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [power,power,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ih (fun l => u (i :: l)),mul_left_comm]

def cross (D : I → I → ℂ) (i : I) := ∑ j, z j * D i j

def quadratic (D : I → I → ℂ) := ∑ i, z i * cross z D i

theorem contraction (D : I → I → ℂ) (i : I) (W : List I → ℂ) (n : ℕ) (p : List I) :
    power z (n+1) (contract D i W p) =
    ((n:ℂ)+1) * cross z D i * power z n (fun l => W (p ++ l)) := by
  induction n generalizing p with
  | zero => simp [power,cross,contract,Finset.sum_mul,mul_assoc]
  | succ n ih =>
    have term (j : I) :
        power z (n+1) (fun l => contract D i W p (j :: l)) =
        D i j * power z (n+1) (fun l => W (p ++ l)) +
          ((n:ℂ)+1) * cross z D i * power z n (fun l => W (p ++ j :: l)) := by
      simp only [contract,power_add,power_mul,ih,List.append_assoc,List.singleton_append]
    rw [power]
    simp_rw [term,mul_add]
    rw [Finset.sum_add_distrib]
    let t := power z (n+1) (fun l => W (p ++ l))
    have left : ∑ j, z j * (D i j * t) = cross z D i * t := by
      simp [cross,Finset.sum_mul,mul_assoc]
    have right (c : ℂ) :
        ∑ j, z j * (c * power z n (fun l => W (p ++ j :: l))) = c * t := by
      dsimp only [t]
      rw [power,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [left,right,Nat.cast_succ]
    dsimp only [t]
    ring

theorem recurrence (D : I → I → ℂ) (n : ℕ) :
    power z (n+2) (wick D) =
    ((n:ℂ)+1) * quadratic z D * power z n (wick D) := by
  rw [power,quadratic,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [wick_cons,contraction,List.nil_append]
  ring

theorem odd_zero (D : I → I → ℂ) (n : ℕ) : power z (2*n+1) (wick D) = 0 := by
  induction n with
  | zero => simp [power,wick,pair,contract]
  | succ n ih => rw [show 2*(n+1)+1 = (2*n+1)+2 by omega,recurrence,ih,mul_zero]

def term (D : I → I → ℂ) (n : ℕ) := power z n (wick D) / (n.factorial : ℂ)

theorem even_term (D : I → I → ℂ) (n : ℕ) :
    term z D (2*n) = (quadratic z D / 2)^n / (n.factorial:ℂ) := by
  induction n with
  | zero => simp [term,power,wick,pair]
  | succ n ih =>
    have e : term z D (2*(n+1)) = term z D (2*n) * (quadratic z D/2) / (n+1:ℂ) := by
      rw [term,term,Nat.mul_succ,recurrence,Nat.factorial_succ,Nat.factorial_succ]
      push_cast
      have h1 : (2:ℂ)*n + 1 ≠ 0 := by exact_mod_cast (by omega : 2*n+1 ≠ 0)
      have h2 : (2:ℂ)*n + 1 + 1 ≠ 0 := by exact_mod_cast (by omega : 2*n+1+1 ≠ 0)
      have h3 : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (by omega : n+1 ≠ 0)
      field_simp
      ring
    rw [e,ih,pow_succ,Nat.factorial_succ]
    push_cast
    rw [div_mul_eq_div_div,div_right_comm,div_mul_eq_mul_div]

theorem hasSum (D : I → I → ℂ) :
    HasSum (term z D) (Complex.exp (quadratic z D / 2)) := by
  have h : HasSum (fun n => term z D (2*n)) (Complex.exp (quadratic z D / 2)) := by
    simp_rw [even_term]
    exact power_exp _
  have u : HasSum (fun n => term z D (2*n+1)) 0 := by simp [term,odd_zero]
  simpa using HasSum.even_add_odd (f := term z D) h u

variable [LinearOrder I]

def source (B : T → T → ℂ) (f : I → T) :=
  Complex.exp (quadratic z (kernel B f) / 2)

theorem normalized (B : T → T → ℂ) (f : I → T) : source (fun _ => 0) B f = 1 := by
  simp [source,quadratic]

theorem ordered_series (B : T → T → ℂ) (f : I → T) :
    HasSum (fun n => power z n (fun l => wick B (arrange f l)) / (n.factorial : ℂ))
      (source z B f) := by
  simp_rw [ordered]
  exact hasSum z _

end
end Theory.OrderedPairings
