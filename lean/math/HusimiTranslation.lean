import math.HusimiDirection
import math.HusimiBulk
import math.FermionCenter

/-!
# The collective oscillator acts by translation on the plane

Moving the evaluation point is the difference between differentiating
one polynomial and multiplying the other by the collective coordinate.
All spectator coordinates cancel by Fock adjointness.
-/
namespace Theory.Husimi
noncomputable section
set_option autoImplicit false
open MatrixOscillator.Slater FockSlice QuantumField MvPolynomial CompletedFock Finset
open scoped InnerProductSpace ComplexConjugate

variable {n : ℕ}

theorem off_slice {i j : Fin n} (h : j ≠ i) (z : ℂ) (p : Fock (Fin n)) :
    slice i z (pderiv j p) = pderiv j (slice i z p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p k hp =>
    rw [pderiv_mul,map_add,map_mul,map_mul,map_mul,pderiv_mul,hp]
    by_cases e : k = i
    · subst k
      rw [slice_X,ite_eq_left rfl,pderiv_C,pderiv_X_of_ne (Ne.symm h),map_zero]
    rw [slice_X,ite_eq_right e,pderiv_X]
    by_cases d : k = j <;> simp [d]

theorem spectator {i j : Fin n} (h : j ≠ i) (p q : Fock (Fin n)) (z : ℂ) :
    atPoint i p (pderiv j q) z = atPoint i (X j * p) q z := by
  rw [atPoint,atPoint,off_slice h,map_mul,slice_X,ite_eq_right h]
  exact congrArg (· * (PlaneGaussian.gaussian z:ℂ))
    (ladder_adjoint j (slice i z p) (slice i z q)).symm

theorem direct_sum (p q : Fock (Fin n)) (z : ℂ) :
    (∑ i, direct i p q z) =
      symbol p (down n 1 q) z - symbol (power n 1 * p) q z := by
  rw [symbol,symbol,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have e : atPoint i p (down n 1 q) z - atPoint i (power n 1 * p) q z =
      ∑ j, (atPoint i p (pderiv j q) z - atPoint i (X j * p) q z) := by
    simp only [derivative_sum,power,pow_one,sum_mul,atPoint,map_sum,inner_sum,sum_inner,
      sum_sub_distrib]
  rw [e,sum_eq_single i (fun j _ h => sub_eq_zero.mpr (spectator h p q z))
    (fun h => (h (mem_univ _)).elim)]
  rw [direct]
  have a : atPoint i (X i * p) q z = conj z * atPoint i p q z := by
    simpa only [pow_one,pow_zero,one_mul,mul_one] using (moment_at p q i 1 0 z).symm
  rw [a]

theorem other_sum (p q : Fock (Fin n)) (z : ℂ) :
    (∑ i, reverseDirect i p q z) =
      symbol (down n 1 p) q z - symbol p (power n 1 * q) z := by
  have e := congrArg conj (direct_sum q p z)
  simp only [map_sum,map_sub,reverse] at e
  rw [← e]
  simp only [direct,reverseDirect,atPoint,map_sub,map_mul,inner_conj_symm,
    Complex.conj_ofReal,starRingEnd_self_apply]

def direction (p q : Fock (Fin n)) (v z : ℂ) :=
  v * (symbol p (down n 1 q) z - symbol (power n 1 * p) q z) +
  conj v * (symbol (down n 1 p) q z - symbol p (power n 1 * q) z)

theorem symbol_direction (p q : Fock (Fin n)) (v z : ℂ) :
    HasLineDerivAt ℝ (symbol p q) (direction p q v z) z v := by
  rw [direction,← direct_sum,← other_sum,mul_sum,mul_sum,← sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => point_direction i p q z v

theorem direction_integrable (p q : Fock (Fin n)) (v : ℂ) :
    MeasureTheory.Integrable (direction p q v) :=
  (((symbol_integrable _ _).sub (symbol_integrable _ _)).const_mul _).add
    (((symbol_integrable _ _).sub (symbol_integrable _ _)).const_mul _)

end
end Theory.Husimi
