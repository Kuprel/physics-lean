import Mathlib
import math.Irreducible

/-!
# Fourth-order Feynman parameter moments of a massless box

Set x₁ = ab, x₃ = a(1−b), x₂ = (1−a)c and x₄ = (1−a)(1−c).
These coordinates on the unit simplex separate the moments.
-/
namespace Theory.GravitonBox
noncomputable section
open Real MeasureTheory Set

def monomial (n m : ℕ) (x : ℝ) := x^n*(1-x)^m

theorem cont (n m : ℕ) : Continuous (monomial n m) := by unfold monomial; fun_prop

theorem beta (n m : ℕ) : (∫ x in (0:ℝ)..1, monomial n m x) =
    (n.factorial:ℝ) * m.factorial / (n+m+1).factorial := by
  induction m generalizing n with
  | zero =>
    simp only [monomial,pow_zero,mul_one,integral_pow,Nat.factorial_succ,
      Nat.factorial_zero,Nat.add_zero]
    simp
    field_simp
  | succ m ih =>
    have d : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt (monomial (n+1) (m+1))
        ((n+1:ℝ)*monomial n (m+1) x - (m+1:ℝ)*monomial (n+1) m x) x := by
      intro x _
      have h := hasDerivAt_id' x
      refine ((h.pow (n+1)).mul ((h.const_sub 1).pow (m+1))).congr_deriv ?_
      simp only [monomial,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Pi.pow_apply]
      ring
    have hn := ((cont n (m+1)).intervalIntegrable (μ := volume) 0 1).const_mul ((n:ℝ)+1)
    have hm := ((cont (n+1) m).intervalIntegrable (μ := volume) 0 1).const_mul ((m:ℝ)+1)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt d (hn.sub hm)
    rw [intervalIntegral.integral_sub hn hm,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,ih (n+1),show n+1+m = n+(m+1) by omega,
      show monomial (n+1) (m+1) 1 = 0 by simp [monomial],
      show monomial (n+1) (m+1) 0 = 0 by simp [monomial],sub_zero,sub_eq_zero] at h
    rw [Nat.factorial_succ n,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
    rw [Nat.factorial_succ m,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    apply mul_left_cancel₀ (by positivity : (n:ℝ)+1 ≠ 0)
    rw [h]
    ring

def crossTerm (s t a b c : ℝ) :=
  s * (a*b * (a*(1-b))) + t * ((1-a)*c * ((1-a)*(1-c)))

theorem coordinates (a b c : ℝ) :
    a*b + (1-a)*c + a*(1-b) + (1-a)*(1-c) = 1 ∧
    (Matrix.det !![b,a,0;-c,0,1-a;1-b,-a,0]) = a*(1-a) := by
  rw [Matrix.det_fin_three]
  simp
  constructor <;> ring

def term (i j k l : ℕ) (a b c : ℝ) :=
  monomial i j a * monomial k k b * monomial l l c

def volume3 (F : ℝ → ℝ → ℝ → ℝ) :=
  ∫ a in (0:ℝ)..1, ∫ b in (0:ℝ)..1, ∫ c in (0:ℝ)..1, F a b c

theorem factored (z : ℝ) (i j k l : ℕ) :
    volume3 (fun a b c => z * term i j k l a b c) =
      z * ((i.factorial:ℝ)*j.factorial / (i+j+1).factorial) *
        ((k.factorial:ℝ)*k.factorial / (k+k+1).factorial) *
        ((l.factorial:ℝ)*l.factorial / (l+l+1).factorial) := by
  unfold volume3 term
  simp only [intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const,beta]
  ring

end
end Theory.GravitonBox
