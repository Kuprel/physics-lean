import math.MinorPairing

/-!
# Removing the trace is an orthogonal projection on matrix polynomials

Subtract the average diagonal entry. Every resulting polynomial is
killed by the trace derivative. Its overlap with a multiple of the
trace vanishes in the matrix occupation inner product.
-/
namespace Theory.MatrixOscillator.Minor
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset CompletedFock
open scoped InnerProductSpace

variable {N : ℕ}

def mean (N : ℕ) := C (N:ℂ)⁻¹ * trace N

def center (N : ℕ) := shift (AlgHom.id ℂ (Ring N)) (mean N)

def column (N k : ℕ) := center N (raw N k)

def power (N q : ℕ) := Matrix.trace (matrix N ^ q)

def probe (N q : ℕ) := center N (power N q)

theorem center_X (i j : Fin N) :
    center N (X (i,j)) = X (i,j) - if i = j then mean N else 0 := by
  simp [center,shift]

theorem trace_eq (N : ℕ) : trace N = ∑ i : Fin N, X (i,i) := rfl

theorem grad_trace (N : ℕ) : gradient (trace N) = (N : Ring N) := by
  rw [trace_eq,gradient]
  simp only [map_sum]
  rw [sum_comm]
  change ∑ i : Fin N, gradient (X (i,i) : Ring N) = _
  simp [grad_X]

theorem grad_mean (n : 0 < N) : gradient (mean N) = 1 := by
  have a : (N:ℂ) ≠ 0 := by exact_mod_cast n.ne'
  rw [mean,grad_mul,grad_const,zero_mul,zero_add,grad_trace,
    ← map_natCast (C : ℂ →+* Ring N),← map_mul,inv_mul_cancel₀ a,map_one]

theorem grad_center (n : 0 < N) (f : Ring N) : gradient (center N f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [algHom_C]
    exact grad_const c
  | add f g a b => rw [map_add,grad_add,a,b,add_zero]
  | mul_X f x h =>
    rcases x with ⟨i,j⟩
    rw [map_mul,grad_mul,h,zero_mul,zero_add,center_X]
    split
    next d =>
      have t (g v : Ring N) : gradient (g-v) = gradient g - gradient v := by
        simp [gradient,sum_sub_distrib]
      rw [t,grad_X,ite_eq_left d,grad_mean n,sub_self,mul_zero]
    next d => rw [sub_zero,grad_X,ite_eq_right d,mul_zero]

theorem discarded (f : Ring N) : trace N ∣ f - center N f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [algHom_C]
    change trace N ∣ C c - C c
    simp
  | add f g a b =>
    rw [map_add,add_sub_add_comm]
    exact dvd_add a b
  | mul_X f x h =>
    rcases x with ⟨i,j⟩
    rw [map_mul,center_X]
    by_cases d : i = j
    · rw [ite_eq_left d,show f * X (i,j) - center N f * (X (i,j) - mean N) =
        (f - center N f) * X (i,j) + center N f * mean N by ring]
      exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
    rw [ite_eq_right d,sub_zero,← sub_mul]
    exact dvd_mul_of_dvd_left h _

theorem project_left (n : 0 < N) (f g : Ring N) :
    pair (center N f) (center N g) = pair f (center N g) := by
  obtain ⟨r,t⟩ := discarded f
  have e : pair (center N g) (f-center N f) = 0 := by
    rw [t,pair_trace,grad_center n,pair,map_zero,inner_zero_left]
  rw [pair,map_sub,inner_sub_right,sub_eq_zero] at e
  simpa only [pair,inner_conj_symm] using congrArg (starRingEnd ℂ) e.symm

end
end Theory.MatrixOscillator.Minor
