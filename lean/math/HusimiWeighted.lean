import math.HusimiBound

/-!
# Weighted Cauchy–Schwarz for transition densities

The cost for a ket only involves factorial norms of polynomials in
the ordinary oscillator space. The bra can vary over the entire core.
-/
namespace Theory.Husimi
noncomputable section
set_option autoImplicit false
open CompletedFock QuantumField MeasureTheory MvPolynomial
open scoped InnerProductSpace ComplexConjugate
open Real (pi)

variable {n : ℕ}

def cost (l : ℕ) (q : Fock (Fin n)) := ∑ i, ‖embed (X i ^ l * q)‖^2

theorem cost_nonneg (l : ℕ) (q : Fock (Fin n)) : 0 ≤ cost l q :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

def radial (l : ℕ) (q : Fock (Fin n)) (z : ℂ) := (‖z‖^l)^2 * density q z

theorem radial_complex (l : ℕ) (q : Fock (Fin n)) (z : ℂ) :
    (radial l q z:ℂ) = conj z ^ l * z^l * symbol q q z := by
  rw [radial,self,Complex.ofReal_mul,← norm_pow,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self, map_pow]

theorem radial_integrable (l : ℕ) (q : Fock (Fin n)) : Integrable (radial l q) := by
  have u := mixed_integrable q q l l
  simp_rw [← radial_complex] at u
  simpa using u.re

theorem radial_mass (l : ℕ) (q : Fock (Fin n)) :
    (∫ z, radial l q z) = pi * cost l q := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [radial_complex,mixed_moment,inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, cost,Complex.ofReal_mul,Complex.ofReal_sum,
    Complex.ofReal_pow]

theorem weighted_point (p q : Fock (Fin n)) (l : ℕ) {s B : ℝ}
    {z w : ℂ} (hw : ‖w‖ ≤ B * ‖z‖^l) :
    2 * s * ‖w * symbol p q z‖ ≤ density p z + (s*B)^2 * radial l q z := by
  have a := nonneg p z
  have b : 0 ≤ (s*B)^2 * radial l q z :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (nonneg q z))
  have e : (s * ‖w * symbol p q z‖)^2 ≤ density p z * ((s*B)^2 * radial l q z) := by
    rw [norm_mul,mul_pow,mul_pow]
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul
      (pow_le_pow_left₀ (norm_nonneg _) hw 2) (pairing_sq p q z)
      (sq_nonneg _) (sq_nonneg _)) (sq_nonneg s))
    unfold radial
    exact le_of_eq (by ring)
  rw [mul_assoc]
  apply le_of_sq_le_sq _ (add_nonneg a b)
  nlinarith [sq_nonneg (density p z - (s*B)^2 * radial l q z)]

theorem weighted (p q : Fock (Fin n)) (l : ℕ) {s B : ℝ} (hs : 0 ≤ s)
    {w : ℂ → ℂ} (hw : ∀ z, ‖w z‖ ≤ B * ‖z‖^l) :
    2 * s * ‖∫ z, w z * symbol p q z‖ ≤
      pi * n * ‖embed p‖^2 + (s*B)^2 * (pi * cost l q) := by
  have h := (radial_integrable l q).const_mul ((s*B)^2)
  have t : ‖∫ z, ((2*s):ℝ) • (w z * symbol p q z)‖ ≤
      ∫ z, density p z + (s*B)^2 * radial l q z := by
    refine norm_integral_le_of_norm_le ((integrable p).add h) (ae_of_all _ fun z => ?_)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact weighted_point p q l (s := s) (hw z)
  rw [integral_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    integral_add (integrable p) h,integral_const_mul,mass,Fintype.card_fin,radial_mass] at t
  exact t

end
end Theory.Husimi
