import Mathlib
import math.Irreducible

/-!
# The inverse-colour polynomial

For k independent uniform colour choices, the probability that
all k are distinct is polynomial in 1/D. Its derivative at zero
counts possible colliding pairs. This holds even when k > D.
-/
namespace Theory.ColourPolynomial
noncomputable section
set_option autoImplicit false
open Real Filter Topology

def avoid (k : ℕ) (t : ℝ) := ∏ j ∈ Finset.range k, (1-j*t)

@[simp] theorem at_zero (k : ℕ) : avoid k 0 = 1 := by simp [avoid]

theorem step (k : ℕ) (t : ℝ) : avoid (k+1) t = avoid k t * (1-k*t) :=
  Finset.prod_range_succ _ _

theorem polynomial (k : ℕ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ k ∧ ∀ t : ℝ, avoid k t = p.eval t := by
  induction k with
  | zero => exact ⟨1,by simp,fun _ => by simp [avoid]⟩
  | succ k h =>
    obtain ⟨p,u,e⟩ := h
    refine ⟨p*(1-Polynomial.C (k:ℝ)*Polynomial.X),?_,fun t => ?_⟩
    · refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add u
        (Polynomial.natDegree_sub_le _ _ |>.trans ?_))
      exact max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
    simp [step,e]

theorem derivative (k : ℕ) :
    HasDerivAt (avoid k) (-(k:ℝ)*((k:ℝ)-1)/2) 0 := by
  induction k with
  | zero =>
    rw [show avoid 0 = fun _ => 1 by ext; simp [avoid]]
    simpa using hasDerivAt_const (0:ℝ) (1:ℝ)
  | succ k h =>
    rw [show avoid (k+1) = fun t => avoid k t * (1-k*t) from funext (step k)]
    apply (h.mul ((hasDerivAt_const (0:ℝ) 1).sub
      ((hasDerivAt_id' (0:ℝ)).const_mul (k:ℝ)))).congr_deriv
    rw [at_zero,Pi.sub_apply]
    push_cast
    ring

variable {D : ℕ} (h : 0 < D)
include h

theorem evaluate (k : ℕ) : avoid k (D:ℝ)⁻¹ = D.descFactorial k / (D:ℝ)^k := by
  induction k with
  | zero => simp [avoid]
  | succ k e =>
    rw [step,e,Nat.descFactorial_succ,Nat.cast_mul]
    by_cases p : k ≤ D
    · rw [Nat.cast_sub p,pow_succ]
      have r : 0 < (D:ℝ) := by positivity
      field_simp
    rw [Nat.descFactorial_of_lt (lt_of_not_ge p)]
    simp

theorem nonneg (k : ℕ) : 0 ≤ avoid k (D:ℝ)⁻¹ := by
  rw [evaluate h]
  positivity

theorem le_one (k : ℕ) : avoid k (D:ℝ)⁻¹ ≤ 1 := by
  induction k with
  | zero => simp [avoid]
  | succ k e =>
    rw [step]
    exact (mul_le_of_le_one_right (nonneg h k) (sub_le_self _ (by positivity))).trans e

theorem collisions (k : ℕ) : 1 - avoid k (D:ℝ)⁻¹ ≤
    (k:ℝ)*((k:ℝ)-1)/2 * (D:ℝ)⁻¹ := by
  induction k with
  | zero => simp [avoid]
  | succ k e =>
    rw [step]
    push_cast
    have a := mul_le_mul_of_nonneg_left (le_one h k)
      (by positivity : 0 ≤ (k:ℝ)*(D:ℝ)⁻¹)
    linarith only [a,e]

theorem slots {r k : ℕ} (b : r ≤ k) :
    (D.choose r:ℝ) / (D:ℝ)^k =
      avoid r (D:ℝ)⁻¹ * ((D:ℝ)⁻¹)^(k-r) / (r.factorial:ℝ) := by
  rw [evaluate h,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,inv_pow]
  have u := Nat.factorial_pos r
  have t : 0 < (D:ℝ) := by positivity
  have e : (D:ℝ)^k = (D:ℝ)^r * (D:ℝ)^(k-r) := by rw [← pow_add,Nat.add_sub_of_le b]
  rw [e]
  field_simp

omit h in
theorem limit (k : ℕ) : Tendsto (fun D : ℕ => avoid k (D:ℝ)⁻¹) atTop (𝓝 1) := by
  have e := (derivative k).continuousAt.tendsto.comp
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  simpa only [Function.comp_def,at_zero] using e

end
end Theory.ColourPolynomial
