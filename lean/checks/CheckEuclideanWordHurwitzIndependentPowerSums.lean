import math.EuclideanWordHurwitzIndependentPowerSums

/-!
# Checks: `cycleSum` as a product of power sums, and their linear independence

The statements of `EuclideanWordHurwitzIndependentPowerSums` written out with Mathlib's own
definitions, a few sanity examples, and the axioms behind the main theorems.
-/
open Theory.EuclideanWord.Hurwitz

/-- The products of power sums `p_μ`, `μ` a partition of `n`, are linearly independent in `n`
variables. -/
example (n : ℕ) :
    LinearIndependent ℚ fun μ : n.Partition => MvPolynomial.psumPart (Fin n) ℚ μ :=
  linearIndependent_psumPart le_rfl

/-- The same with any number `N ≥ n` of variables. -/
example {n N : ℕ} (h : n ≤ N) :
    LinearIndependent ℚ fun μ : n.Partition => MvPolynomial.psumPart (Fin N) ℚ μ :=
  linearIndependent_psumPart h

/-- The same with Mathlib's `psumPart` and `psum` unfolded: the vector of the partition `μ` is
the product over the parts `ℓ` of `μ` of `∑ᵢ xᵢ ^ ℓ`. -/
example {n N : ℕ} (h : n ≤ N) :
    LinearIndependent ℚ fun μ : n.Partition =>
      (μ.parts.map fun ℓ => ∑ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) ℚ) ^ ℓ).prod :=
  linearIndependent_psumPart h

/-- `cycleSum` is the power-sum product of the cycle partition. -/
example {n : ℕ} (N : ℕ) (σ : Equiv.Perm (Fin n)) :
    cycleSum N σ = MvPolynomial.psumPart (Fin N) ℚ σ.partition :=
  cycleSum_eq_psumPart N σ

/-- Written out: cycle lengths, and a factor `p₁` for every fixed point. -/
example {n : ℕ} (N : ℕ) (σ : Equiv.Perm (Fin n)) :
    cycleSum N σ = (σ.cycleType.map (MvPolynomial.psum (Fin N) ℚ)).prod *
      MvPolynomial.psum (Fin N) ℚ 1 ^ (n - σ.supportFinset.card) :=
  cycleSum_eq_prod_cycleType N σ

/-- The identity permutation gives `p₁ ^ n`. -/
example {n : ℕ} (N : ℕ) :
    cycleSum N (1 : Equiv.Perm (Fin n)) = MvPolynomial.psum (Fin N) ℚ 1 ^ n := by
  rw [cycleSum_eq_prod_cycleType, Equiv.Perm.cycleType_one, Equiv.Perm.supportFinset_one]
  simp

/-- The product over the orbits, indexed by the orbit labels. -/
example {n : ℕ} (N : ℕ) (σ : Equiv.Perm (Fin n)) :
    cycleSum N σ = ∏ r ∈ orbitLabels σ,
      MvPolynomial.psum (Fin N) ℚ (Finset.univ.filter fun k => orbitLabel σ k = r).card :=
  cycleSum_eq_prod_psum N σ

/-- The orbit sizes add up to the number of sheets. -/
example {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∑ r ∈ orbitLabels σ, (Finset.univ.filter fun k => orbitLabel σ k = r).card = n := by
  rw [sum_card_orbit, Fintype.card_fin]

/-- Every partition of `n` is the cycle partition of a permutation of `n` points. -/
example {n : ℕ} (μ : n.Partition) :
    ∃ σ : Equiv.Perm (Fin n), σ.partition.parts = μ.parts := by
  obtain ⟨σ, rfl⟩ := exists_cyclePartition_eq μ
  exact ⟨σ, rfl⟩

/-- The cycle partition is constant on conjugacy classes. -/
example {n : ℕ} (σ π : Equiv.Perm (Fin n)) :
    cyclePartition (π * σ * π⁻¹) = cyclePartition σ :=
  cyclePartition_conj σ π

#print axioms linearIndependent_psumPart
#print axioms cycleSum_eq_psumPart
#print axioms cycleSum_eq_prod_cycleType
#print axioms cycleSum_eq_prod_psum
#print axioms exists_cyclePartition_eq
#print axioms sum_comp_cyclePartition_smul_cycleSum
