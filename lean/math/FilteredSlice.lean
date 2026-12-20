import math.OrbitalWindow
import math.SlaterNorm

/-!
# The filtered moment of a Fock slice

Resolve one coordinate of a monomial against an arbitrary
polynomial. The attenuation depends on the initial level.
-/
namespace Theory.Husimi
noncomputable section
set_option autoImplicit false
open FockSlice MeasureTheory MvPolynomial CompletedFock QuantumField
open MatrixOscillator MatrixOscillator.Slater
open Real (pi)
open scoped InnerProductSpace

variable {n : ℕ} {y : ℝ}

theorem shade_test (r : ℕ) (hy : 0 < y) : Test (fun z => (shade r y z:ℂ)) :=
  ⟨Complex.continuous_ofReal.comp (shade_cont _ hy),1,fun z => by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (shade_bounds r hy z).1]
    exact (shade_bounds r hy z).2⟩

theorem shaded_slice (r : ℕ) (hy : 0 < y) (i : Fin n) (s : Fin n →₀ ℕ)
    (a : ℂ) (q : Fock (Fin n)) :
    (∫ z, (shade r y z:ℂ) * atPoint i (monomial s a) q z) =
      average (s i) r y * (∫ z, atPoint i (monomial s a) q z) := by
  induction q using MvPolynomial.induction_on' with
  | add q t hq ht =>
    have e (z : ℂ) : atPoint i (monomial s a) (q+t) z =
        atPoint i (monomial s a) q z + atPoint i (monomial s a) t z := by
      simp only [atPoint,map_add,inner_add_right,add_mul]
    have u (p : Fock (Fin n)) := (coordinate i (monomial s a) p).1
    have v (p : Fock (Fin n)) := (shade_test r hy).mul_integrable (u p)
    simp only [e,mul_add]
    rw [integral_add (v _) (v _),integral_add (u _) (u _),hq,ht,mul_add]
  | monomial t b =>
    simp only [at_monomials,mul_left_comm (↑(shade r y _):ℂ) (inner ℂ _ _)]
    rw [integral_const_mul,integral_const_mul,shade_mixed]
    ring

theorem filtered_slice (l r : ℕ) (hy : 0 < y) (i : Fin n) (s : Fin n →₀ ℕ)
    (a : ℂ) (q : Fock (Fin n)) :
    (∫ z, filterMode l r y z * atPoint i (monomial s a) q z) =
      (pi:ℂ) * (average (s i) r y * ⟪embed (jets i l (monomial s a)),embed q⟫_ℂ) := by
  have w (z : ℂ) : z^l * atPoint i (monomial s a) q z =
      atPoint i (monomial s a) (X i^l*q) z := by
    simpa only [pow_zero,one_mul] using moment_at (monomial s a) q i 0 l z
  simp only [filterMode,mul_assoc,w]
  rw [shaded_slice _ hy,(coordinate _ _ _).2]
  have t := congrArg (starRingEnd ℂ) (powers_adjoint i l q (monomial s a))
  simp only [inner_conj_symm] at t
  rw [t]
  ring

theorem filtered_product {l r : ℕ} (h : l ≤ r) (hy : 0 < y) (s : Levels n)
    (σ : Equiv.Perm (Fin n)) (q : Fock (Fin n)) :
    form (filterMode l r y) (product s σ) q =
      ∑ j, (average (s j) r y:ℂ) *
        ⟪embed (((s j).descFactorial l:ℂ) • product (Slater.lower s j l) σ),embed q⟫_ℂ := by
  have t (i : Fin n) := (filter_test h hy).mul_integrable (coordinate i (product s σ) q).1
  simp only [form,symbol,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => t i),← Equiv.sum_comp σ,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [as_monomial s,filtered_slice l r hy,at_index,Equiv.symm_apply_apply,← as_monomial,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
  rw [factor s σ j,jets_power _ _ _ (constant_rest s σ j _ (Finset.notMem_erase _ _)),
    Slater.lower,change_one,MvPolynomial.smul_eq_C_mul,map_natCast]

end
end Theory.Husimi
