import math.SeaCancellation
import math.TracelessSector

/-!
# Removing the collective coordinate from the dual state

The first annihilation operation differentiates simultaneous shifts
of the particle coordinates. Its kernel consists exactly of the
shift-invariant polynomials.
-/
namespace Theory.MatrixOscillator.Slater
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset QuantumField
variable {n p : ℕ}

theorem derivative_sum (q : Poly (Fin n)) : down n 1 q = ∑ i, pderiv i q := by
  simp [down_apply,jets,fockLower_apply]

theorem derivative_mul (q : Poly (Fin n)) (j : Fin n) :
    down n 1 (q * X j) = down n 1 q * X j + q := by
  simp only [derivative_sum,pderiv_mul,sum_add_distrib,sum_mul,pderiv_X]
  simp [Pi.single_apply]

theorem derivative_translation (q : Poly (Fin n)) (x : Fin n → ℂ) (c : ℂ) :
    HasDerivAt (fun u : ℂ => eval x (shift u q)) (eval x (shift c (down n 1 q))) c := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp only [derivative_sum,pderiv_C,sum_const_zero,map_zero,shift,aeval_C]
    exact hasDerivAt_const _ _
  | add f g a b => simpa only [map_add,Pi.add_def] using a.add b
  | mul_X f i a =>
    have d := (hasDerivAt_const c (x i)).add (hasDerivAt_id' c)
    simp only [map_mul, shift_X, map_add,eval_C,eval_X,derivative_mul]
    simpa only [zero_add,mul_one,Pi.add_def,Pi.mul_def] using a.mul d

theorem shift_zero (q : Poly (Fin n)) : shift 0 q = q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [shift]
  | add f g a b => rw [map_add,a,b]
  | mul_X f i a => simp [a,shift_X]

theorem centered (q : Poly (Fin n)) : (∀ c, shift c q = q) ↔ down n 1 q = 0 := by
  constructor
  · intro h
    apply MvPolynomial.funext
    intro x
    have d := derivative_translation q x 0
    rw [shift_zero] at d
    simp_rw [h] at d
    rw [map_zero]
    exact d.unique (hasDerivAt_const _ _)
  · intro h c
    apply MvPolynomial.funext
    intro x
    have d (t : ℂ) : HasDerivAt (fun u : ℂ => eval x (shift u q)) 0 t := by
      simpa only [h,map_zero] using derivative_translation q x t
    have e := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt)
      (fun t => (d t).deriv) c 0
    simpa only [shift_zero] using e

theorem dual_anti (n p : ℕ) : Alternating (dual n p) := by
  intro σ
  rw [dual,map_sum,mul_sum]
  exact sum_congr rfl fun j _ => by rw [term,map_smul,excited,anti, mul_smul_comm]

theorem dual_relative (h : 1 < p) (hp : p ≤ n) : dual n p ∈ relative n :=
  ⟨dual_anti n p, (centered _).mpr (lower_vanish zero_lt_one h hp)⟩

end
end Theory.MatrixOscillator.Slater
