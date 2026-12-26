import math.FockSlice

/-!
# One-body Husimi densities and all their complex moments

The two-dimensional measure is d²z/π. The integral of the density
of a normalized n-particle polynomial is n. Holomorphic moments act
as multiplication by the ordinary power sums.
-/
namespace Theory.Husimi
noncomputable section
set_option autoImplicit false
open FockSlice CompletedFock QuantumField MeasureTheory MvPolynomial
open Real (pi)
open scoped InnerProductSpace ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def symbol (p q : Fock ι) (z : ℂ) : ℂ := ∑ i, atPoint i p q z

def evaluation (p : Fock ι) (z : ℂ) : ℝ := ∑ i, ‖embed (slice i z p)‖^2

def density (p : Fock ι) (z : ℂ) := evaluation p z * PlaneGaussian.gaussian z

theorem nonneg (p : Fock ι) (z : ℂ) : 0 ≤ density p z :=
  mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le

theorem self (p : Fock ι) (z : ℂ) : symbol p p z = (density p z : ℂ) := by
  simp only [symbol, atPoint, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    density, evaluation, Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul,
    Complex.ofReal_pow]

theorem symbol_continuous (p q : Fock ι) : Continuous (symbol p q) :=
  continuous_finsetSum _ fun _ _ => continuous_atPoint _ _ _

theorem symbol_integrable (p q : Fock ι) : Integrable (symbol p q) :=
  integrable_finsetSum _ fun _ _ => (coordinate _ _ _).1

theorem continuous (p : Fock ι) : Continuous (density p) := by
  simpa [Function.comp_def, self] using Complex.continuous_re.comp (symbol_continuous p p)

theorem integrable (p : Fock ι) : Integrable (density p) := by
  simpa [self] using (symbol_integrable p p).re

theorem mass_pair (p q : Fock ι) :
    (∫ z, symbol p q z) = (pi:ℂ) * Fintype.card ι * ⟪embed p,embed q⟫_ℂ := by
  unfold symbol
  rw [integral_finsetSum _ (fun i _ => (coordinate i p q).1)]
  simp only [(coordinate _ p q).2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem mass (p : Fock ι) :
    (∫ z, density p z) = pi * Fintype.card ι * ‖embed p‖^2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [← self, mass_pair, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow]

theorem moment_at (p q : Fock ι) (i : ι) (l k : ℕ) (z : ℂ) :
    conj z ^ l * z^k * atPoint i p q z = atPoint i (X i^l * p) (X i^k * q) z := by
  simp only [atPoint, map_mul, map_pow, slice_X, ite_true]
  simp only [← map_pow C, ← MvPolynomial.smul_eq_C_mul, map_smul, inner_smul_left, inner_smul_right]
  rw [map_pow]
  ring

theorem mixed_integrable (p q : Fock ι) (l k : ℕ) :
    Integrable (fun z : ℂ => conj z ^ l * z^k * symbol p q z) := by
  simp only [symbol, Finset.mul_sum, moment_at]
  exact integrable_finsetSum _ fun _ _ => (coordinate _ _ _).1

theorem mixed_moment (p q : Fock ι) (l k : ℕ) :
    (∫ z : ℂ, conj z ^ l * z^k * symbol p q z) =
      (pi:ℂ) * ∑ i, ⟪embed (X i^l * p),embed (X i^k * q)⟫_ℂ := by
  simp only [symbol, Finset.mul_sum, moment_at]
  rw [integral_finsetSum _ (fun i _ => (coordinate i (X i^l * p) (X i^k * q)).1)]
  exact Finset.sum_congr rfl fun _ _ => (coordinate _ _ _).2

theorem moment (p q : Fock ι) (k : ℕ) :
    (∫ z : ℂ, z ^ k * symbol p q z) =
      (pi:ℂ) * ⟪embed p,embed ((∑ i, X i^k) * q)⟫_ℂ := by
  simpa only [pow_zero, one_mul, Finset.sum_mul, map_sum, inner_sum] using mixed_moment p q 0 k

end
end Theory.Husimi
