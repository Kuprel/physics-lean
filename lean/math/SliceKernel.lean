import math.FockSlice

/-!
# Finite reproducing kernels for one coordinate

The truncation need only match the degree in the coordinate being
tested. This leaves the other coordinates free for a simultaneous
exclusion estimate.
-/
namespace Theory.FockSlice
noncomputable section
set_option autoImplicit false
open MvPolynomial QuantumField CompletedFock
open scoped InnerProductSpace ComplexConjugate
variable {ι : Type} [DecidableEq ι]

theorem slice_twice (i : ι) (z w : ℂ) (p : Fock ι) :
    slice i z (slice i w p) = slice i w p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial s a => rw [slice_monomial, map_smul, fixed Finsupp.erase_same]

theorem degree_slice (i j : ι) (z : ℂ) (p : Fock ι) :
    (slice j z p).degreeOf i ≤ if i = j then 0 else p.degreeOf i := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [slice_monomial, MvPolynomial.smul_eq_C_mul]
  apply (degreeOf_C_mul_le _ _ _).trans
  rw [degreeOf_monomial_eq _ _ (mem_support_iff.mp hs)]
  split
  · subst j; simp
  · next h => rw [Finsupp.erase_ne h]; exact monomial_le_degreeOf _ hs

def coherent (i : ι) (z : ℂ) (d : ℕ) : Fock ι :=
  ∑ k ∈ Finset.range (d+1), (conj z ^ k / k.factorial) • X i ^ k

def component (i : ι) (z : ℂ) (d : ℕ) (p : Fock ι) :=
  coherent i z d * slice i z p

theorem degree_coherent (i j : ι) (z : ℂ) (d : ℕ) :
    (coherent j z d).degreeOf i ≤ if i = j then d else 0 := by
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun k hk => ?_)
  rw [MvPolynomial.smul_eq_C_mul]
  apply (degreeOf_C_mul_le _ _ _).trans
  split
  · subst j; rw [degreeOf_X_self_pow]; exact Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  · next h => rw [degreeOf_X_pow_of_ne _ h]

theorem degree_component (i j : ι) (z : ℂ) (d : ℕ) (p : Fock ι) (h : p.degreeOf i ≤ d) :
    (component j z d p).degreeOf i ≤ d := by
  apply (degreeOf_mul_le _ _ _).trans
  apply (add_le_add (degree_coherent i j z d) (degree_slice i j z p)).trans
  split <;> simp [h]

theorem reinsert (i : ι) (k : ℕ) (s t : ι →₀ ℕ) :
    t = Finsupp.single i k + s.erase i ↔ k = t i ∧ t.erase i = s.erase i := by
  constructor
  · rintro rfl
    refine ⟨by simp, ?_⟩
    ext j
    by_cases h : j = i
    · subst j; simp
    · simp [Finsupp.erase_ne h]
  · rintro ⟨rfl,e⟩
    rw [← e]
    ext j
    by_cases h : j = i
    · subst j; simp
    · simp [Finsupp.erase_ne h, Finsupp.single_eq_of_ne h]

variable [Fintype ι]

theorem slice_pair (i : ι) (z : ℂ) (p : Fock ι) (k : ℕ) (t : ι →₀ ℕ) (b : ℂ) :
    ⟪embed (X i^k * slice i z p), embed (monomial t b)⟫_ℂ =
      if k = t i then ((t i).factorial:ℂ) *
        ⟪embed (slice i z p), embed (monomial (t.erase i) b)⟫_ℂ else 0 := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, mul_add, inner_add_left, hp, hq]
    split <;> simp
  | monomial s a =>
    rw [slice_monomial, mul_smul_comm, map_smul, map_smul, inner_smul_left, inner_smul_left,
      X_pow_eq_monomial, monomial_mul_monomial, against_monomial, against_monomial, one_mul,
      coeff_monomial, coeff_monomial]
    by_cases h : t = Finsupp.single i k + s.erase i
    · obtain ⟨e,g⟩ := (reinsert i k s t).mp h
      rw [ite_eq_left h.symm, ite_eq_left e, ite_eq_left g.symm, ← h, weight_split i t, g,
        Complex.ofReal_mul, Complex.ofReal_natCast]
      ring
    · rw [ite_eq_right (Ne.symm h), mul_zero, mul_zero]
      split
      · next e =>
        rw [ite_eq_right (fun g => h ((reinsert _ _ _ _).mpr ⟨e,g.symm⟩)), mul_zero, mul_zero,
          mul_zero]
      · rfl

theorem reproduce (i : ι) (z : ℂ) (d : ℕ) (p q : Fock ι) (h : q.degreeOf i ≤ d) :
    ⟪embed (component i z d p),embed q⟫_ℂ =
      ⟪embed (slice i z p),embed (slice i z q)⟫_ℂ := by
  rw [q.as_sum, map_sum, inner_sum, map_sum, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have e : t i ∈ Finset.range (d+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((monomial_le_degreeOf i ht).trans h))
  simp only [component, coherent, Finset.sum_mul, smul_mul_assoc, map_sum, sum_inner,
    map_smul, inner_smul_left, slice_pair, mul_ite, mul_zero, Finset.sum_ite_eq', ite_eq_left e,
    map_div₀, map_pow, starRingEnd_self_apply, map_natCast, slice_monomial, inner_smul_right]
  have hn : ((t i).factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

end
end Theory.FockSlice
