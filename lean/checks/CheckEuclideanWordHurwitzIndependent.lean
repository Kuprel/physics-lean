import math.EuclideanWordHurwitzIndependent

/-!
# Checks for the independence of the products of power sums

The examples restate the main theorem with the definitions written out, its version with more
variables than sheets, the formula for the coefficients, and the two facts about permutations
that the proof rests on. The axiom reports cover the main results.
-/

open Theory.EuclideanWord.Hurwitz

/-- The statement of the shared definition file. -/
example (n : ℕ) : Independent n :=
  independent n

/-- **Independence**, written out: a rational function of a permutation of `n` sheets that is
constant on conjugacy classes and whose combination of the polynomials `cycleSum n σ` in `n`
variables vanishes is zero. -/
example (n : ℕ) (φ : Equiv.Perm (Fin n) → ℚ)
    (hφ : ∀ σ π : Equiv.Perm (Fin n), φ (π * σ * π⁻¹) = φ σ)
    (h : (∑ σ : Equiv.Perm (Fin n), φ σ • cycleSum n σ) = 0) : φ = 0 :=
  independent n φ (mem_classSpace.mpr hφ) h

/-- The same with any number `N ≥ n` of variables. -/
example (n N : ℕ) (hN : n ≤ N) (φ : Equiv.Perm (Fin n) → ℚ)
    (hφ : ∀ σ π : Equiv.Perm (Fin n), φ (π * σ * π⁻¹) = φ σ)
    (h : (∑ σ : Equiv.Perm (Fin n), φ σ • cycleSum N σ) = 0) : φ = 0 :=
  independent_of_le hN (mem_classSpace.mpr hφ) h

/-- With one colour every colouring is constant, so `cycleSum 1 σ` is the same polynomial for
every `σ`: in one variable the polynomials of different conjugacy classes coincide. This is why
the theorem asks for at least as many variables as sheets. -/
example (n : ℕ) (σ τ : Equiv.Perm (Fin n)) : cycleSum 1 σ = cycleSum 1 τ := by
  unfold cycleSum
  refine Finset.sum_congr rfl fun f _ => ?_
  have hσ : ∀ k, f (σ k) = f k := fun k => Subsingleton.elim _ _
  have hτ : ∀ k, f (τ k) = f k := fun k => Subsingleton.elim _ _
  rw [if_pos hσ, if_pos hτ]

/-- Independence as injectivity on the functions that are constant on conjugacy classes. -/
example (n : ℕ) (φ ψ : Equiv.Perm (Fin n) → ℚ) (hφ : φ ∈ classSpace n) (hψ : ψ ∈ classSpace n)
    (h : (∑ σ : Equiv.Perm (Fin n), φ σ • cycleSum n σ) =
      ∑ σ : Equiv.Perm (Fin n), ψ σ • cycleSum n σ) : φ = ψ :=
  eq_of_sum_smul_cycleSum_eq le_rfl hφ hψ h

/-- The coefficient of a monomial in `cycleSum N σ` counts colourings, for any number of
colours. -/
example (n N : ℕ) (σ : Equiv.Perm (Fin n)) (m : Fin N →₀ ℕ) :
    MvPolynomial.coeff m (cycleSum N σ) =
      ((Finset.univ.filter fun g : Fin n → Fin N =>
        (∀ k, g (σ k) = g k) ∧ colourCounts g = m).card : ℚ) :=
  coeff_cycleSum_eq_card σ m

/-- The colour counts of a colouring count the sheets of each colour. -/
example (n N : ℕ) (f : Fin n → Fin N) (c : Fin N) :
    colourCounts f c = (Finset.univ.filter fun k => f k = c).card :=
  colourCounts_apply f c

/-- Permutations of a finite set with the same orbits are conjugate. -/
example (n : ℕ) (σ ρ : Equiv.Perm (Fin n)) (h : ∀ k l, σ.SameCycle k l ↔ ρ.SameCycle k l) :
    IsConj σ ρ :=
  isConj_of_sameCycle_iff h

/-- Colourings that use every colour equally often differ by a permutation of the sheets. -/
example (n N : ℕ) (f g : Fin n → Fin N) (h : colourCounts g = colourCounts f) :
    ∃ π : Equiv.Perm (Fin n), ∀ k, g k = f (π k) :=
  exists_perm_comp_eq fun c => by rw [← colourCounts_apply, ← colourCounts_apply, h]

/-- The labels of the orbits separate exactly the orbits. -/
example (n : ℕ) (ρ : Equiv.Perm (Fin n)) (k l : Fin n) :
    orbitLabel ρ k = orbitLabel ρ l ↔ ρ.SameCycle k l :=
  orbitLabel_eq_iff ρ

#print axioms independent
#print axioms independent_of_le
#print axioms eq_of_sum_smul_cycleSum_eq
#print axioms coeff_cycleSum_eq_card
#print axioms isConj_of_sameCycle_iff
#print axioms exists_perm_comp_eq
#print axioms orbitLabel_eq_iff
