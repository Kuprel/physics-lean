import math.HusimiMoments
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Infinitesimal translation of a sliced Fock state

Differentiate along a real line with an arbitrary complex direction.
The two coefficients in the resulting real-linear map distinguish the
holomorphic and antiholomorphic derivatives of the transition density.
-/
namespace Theory.Husimi
noncomputable section
set_option autoImplicit false
open FockSlice QuantumField MvPolynomial CompletedFock
open scoped InnerProductSpace ComplexConjugate

theorem displacement (z v : ℂ) :
    HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z

theorem square_direction (z v : ℂ) :
    HasDerivAt (fun t : ℝ => (↑(‖z + t • v‖^2):ℂ)) (v * conj z + conj v * z) 0 := by
  have e (t : ℝ) : (↑(‖z + t • v‖^2):ℂ) = conj (z + t • v) * (z + t • v) := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
  simp_rw [e]
  simpa only [zero_smul,add_zero,Complex.star_def,mul_comm v,add_comm]
    using! (displacement z v).star.mul (displacement z v)

theorem gaussian_direction (z v : ℂ) :
    HasDerivAt (fun t : ℝ => (PlaneGaussian.gaussian (z + t • v):ℂ))
      (-(v * conj z + conj v * z) * (PlaneGaussian.gaussian z:ℂ)) 0 := by
  simp only [PlaneGaussian.gaussian,Complex.ofReal_exp,Complex.ofReal_neg]
  simpa only [Pi.neg_apply,zero_smul,add_zero,mul_comm (Complex.exp _)] using! (square_direction z v).neg.cexp

variable {n : ℕ}

theorem slice_direction (i : Fin n) (p : Fock (Fin n)) (z v : ℂ) :
    HasDerivAt (fun t : ℝ => embed (slice i (z+t • v) p))
      (v • embed (slice i z (pderiv i p))) 0 := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add,smul_add]
    exact hp.add hq
  | monomial d c =>
    have e : (d - Finsupp.single i 1).erase i = d.erase i := by
      ext j
      by_cases h : j = i
      · subst j; simp
      simp [Finsupp.erase_ne h,Finsupp.single_eq_of_ne h]
    rw [pderiv_monomial,slice_monomial,e,Finsupp.tsub_apply,Finsupp.single_eq_same,
      mul_comm c,← smul_eq_mul,← smul_monomial,map_smul,map_smul]
    simp only [slice_monomial,map_smul]
    apply (((displacement z v).pow (d i)).smul_const (embed (monomial (d.erase i) c))).congr_deriv
    simp only [zero_smul,add_zero,smul_smul]
    congr 1
    ring

def direct (i : Fin n) (p q : Fock (Fin n)) (z : ℂ) :=
  atPoint i p (pderiv i q) z - conj z * atPoint i p q z
def reverseDirect (i : Fin n) (p q : Fock (Fin n)) (z : ℂ) :=
  atPoint i (pderiv i p) q z - z * atPoint i p q z

theorem point_direction (i : Fin n) (p q : Fock (Fin n)) (z v : ℂ) :
    HasLineDerivAt ℝ (atPoint i p q)
      (v * direct i p q z + conj v * reverseDirect i p q z) z v := by
  apply (((slice_direction i p z v).inner ℂ (slice_direction i q z v)).mul
    (gaussian_direction z v)).congr_deriv
  simp only [direct,reverseDirect,atPoint,zero_smul,add_zero,inner_smul_left,inner_smul_right]
  ring

end
end Theory.Husimi
