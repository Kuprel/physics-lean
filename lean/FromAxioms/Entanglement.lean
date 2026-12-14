import FromAxioms.Shannon
import FromAxioms.Universal

/-!
# Purification and the entropy triangle inequality

A vector on a product is also a rectangular matrix of amplitudes. Its two
reduced states have the same characteristic roots after zeros are removed.
We apply this to a purification of a mixed state, then use subadditivity
on two different pairs of the resulting three systems.
-/

namespace FromAxioms.Entanglement

open Matrix Real Composite Universal Shannon
open scoped ComplexOrder

variable {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

/-- Every density matrix is the reduction of a normalized pure state.
The second copy of the index set stores the spectral label. -/
theorem purification {ρ : Matrix A A ℂ} (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∃ ψ : A × A → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ ptraceB (ketbra ψ ψ) = ρ := by
  obtain ⟨p, u, hp, _, _, mix⟩ := mixture_of_orthogonal_pure_states ρ hρ ht
  let ψ : A × A → ℂ := fun x => (√(p x.2) : ℂ) * u x.2 x.1
  have red : ptraceB (ketbra ψ ψ) = ρ := by
    rw [mix]
    ext i j
    rw [ptraceB_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    have sq : (√(p l) : ℂ) ^ 2 = (p l : ℂ) := by
      exact_mod_cast Real.sq_sqrt (hp l)
    simp only [ketbra_apply, ψ, star_mul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_apply, smul_eq_mul]
    rw [← sq]
    ring
  exact ⟨ψ, by rw [← ketbra_trace, ← ptraceB_trace, red, ht], red⟩

/-- Characteristic roots with algebraic multiplicity, omitting only zeros. -/
noncomputable def nonzeroSpectrum (ρ : Matrix A A ℂ) : Multiset ℂ :=
  ρ.charpoly.roots.filter (· ≠ 0)

private theorem remove_padding (ρ : Matrix A A ℂ) (n : ℕ) :
    (Polynomial.X ^ n * ρ.charpoly).roots.filter (· ≠ 0) = nonzeroSpectrum ρ := by
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
    ρ.charpoly_monic.ne_zero), Polynomial.roots_X_pow, Multiset.filter_add]
  have hz : (n • ({0} : Multiset ℂ)).filter (· ≠ 0) = 0 := by
    induction n with
    | zero => simp
    | succ n ih => simp [succ_nsmul, Multiset.filter_add, ih]
  rw [hz, zero_add]
  rfl

/-- For a pure pair the two spectra can differ only in the number of zeros.
No normalization or equality of dimensions is needed. -/
theorem pure_nonzero_spectrum (ψ : A × B → ℂ) :
    nonzeroSpectrum (ptraceB (ketbra ψ ψ)) = nonzeroSpectrum (ptraceA (ketbra ψ ψ)) := by
  let M : Matrix A B ℂ := Matrix.of fun i j => ψ (i, j)
  have left : M * Mᴴ = ptraceB (ketbra ψ ψ) := by
    ext i j
    simp [M, Matrix.mul_apply, ptraceB_apply, ketbra_apply]
  have right : Mᴴ * M = (ptraceA (ketbra ψ ψ))ᵀ := by
    ext i j
    simp [M, Matrix.mul_apply, ptraceA_apply, ketbra_apply, mul_comm]
  have h := Matrix.charpoly_mul_comm' M Mᴴ
  rw [left, right, Matrix.charpoly_transpose] at h
  rw [← remove_padding _ (Fintype.card B), ← remove_padding (ptraceA _) (Fintype.card A), h]

private theorem sum_without_zero (s : Multiset ℂ) (f : ℂ → ℝ) (hf : f 0 = 0) :
    ((s.filter (· ≠ 0)).map f).sum = (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    by_cases hz : z = 0
    · simp [hz, hf, ih]
    · simp [hz, ih]

/-- Express entropy using only the nonzero characteristic roots. -/
theorem entropy_from_spectrum (k : ℝ) {ρ : Matrix A A ℂ} (hρ : ρ.PosSemidef) :
    vonNeumann k ρ = -k * ((nonzeroSpectrum ρ).map (fun z => z.re * log z.re)).sum := by
  rw [vonNeumann_eq_shannon k hρ, shannon, nonzeroSpectrum, sum_without_zero _ _ (by simp),
    hρ.isHermitian.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  rfl

/-- The two parts of a pure state have equal entropy. -/
theorem pure_reduced_entropy (k : ℝ) (ψ : A × B → ℂ) :
    vonNeumann k (ptraceB (ketbra ψ ψ)) = vonNeumann k (ptraceA (ketbra ψ ψ)) := by
  have hp := ketbra_posSemidef ψ
  rw [entropy_from_spectrum k (ptraceB_posSemidef hp),
    entropy_from_spectrum k (ptraceA_posSemidef hp), pure_nonzero_spectrum]

/-- For pure ABC, S(A) = S(BC) ≤ S(B) + S(C). The input is grouped
as (AB)C so that it can be supplied by purification of AB. -/
theorem pure_triangle (k : ℝ) (hk : 0 < k) (ψ : (A × B) × C → ℂ)
    (norm : star ψ ⬝ᵥ ψ = 1) :
    vonNeumann k (ptraceB (ptraceB (ketbra ψ ψ))) ≤
      vonNeumann k (ptraceA (ptraceB (ketbra ψ ψ))) + vonNeumann k (ptraceA (ketbra ψ ψ)) := by
  let φ : A × (B × C) → ℂ := fun x => ψ ((x.1, x.2.1), x.2.2)
  have redA : ptraceB (ptraceB (ketbra ψ ψ)) = ptraceB (ketbra φ φ) := by
    ext i j
    simp only [ptraceB_apply, Fintype.sum_prod_type, ketbra_apply, φ]
  have redB : ptraceA (ptraceB (ketbra ψ ψ)) = ptraceB (ptraceA (ketbra φ φ)) := by
    ext i j
    simp only [ptraceA_apply, ptraceB_apply, ketbra_apply, φ]
    rw [Finset.sum_comm]
  have redC : ptraceA (ketbra ψ ψ) = ptraceA (ptraceA (ketbra φ φ)) := by
    ext i j
    simp only [ptraceA_apply, Fintype.sum_prod_type, ketbra_apply, φ]
    rw [Finset.sum_comm]
  have ht : (ptraceA (ketbra φ φ)).trace = 1 := by
    rw [← ptraceA_trace (ptraceA (ketbra φ φ)), ← redC, ptraceA_trace, ketbra_trace, norm]
  rw [redA, redB, redC, pure_reduced_entropy]
  exact vonNeumann_subadd k hk (ptraceA_posSemidef (ketbra_posSemidef φ)) ht

/-- **Araki-Lieb inequality.** The difference between the entropies of
the two parts is at most the entropy of the whole. -/
theorem araki_lieb (k : ℝ) (hk : 0 < k) {ρ : Matrix (A × B) (A × B) ℂ}
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    |vonNeumann k (ptraceB ρ) - vonNeumann k (ptraceA ρ)| ≤ vonNeumann k ρ := by
  obtain ⟨ψ, norm, red⟩ := purification hρ ht
  have env : vonNeumann k (ptraceA (ketbra ψ ψ)) = vonNeumann k ρ :=
    (pure_reduced_entropy k ψ).symm.trans (congrArg (vonNeumann k) red)
  have left := pure_triangle k hk ψ norm
  rw [red, env] at left
  let φ : (B × A) × (A × B) → ℂ := fun x => ψ (x.1.swap, x.2)
  have same : ptraceA (ketbra φ φ) = ptraceA (ketbra ψ ψ) := by
    ext i j
    simp only [ptraceA_apply, Fintype.sum_prod_type, ketbra_apply, φ, Prod.swap_prod_mk]
    rw [Finset.sum_comm]
  have norm' : star φ ⬝ᵥ φ = 1 := by
    rw [← ketbra_trace, ← ptraceA_trace, same, ptraceA_trace, ketbra_trace, norm]
  have swapped : ∀ i j, ptraceB (ketbra φ φ) i j = ρ i.swap j.swap := by
    rw [← red]
    exact fun _ _ => rfl
  have redA : ptraceA (ptraceB (ketbra φ φ)) = ptraceB ρ := by
    ext i j
    simp only [ptraceA_apply, ptraceB_apply ρ, swapped, Prod.swap_prod_mk]
  have redB : ptraceB (ptraceB (ketbra φ φ)) = ptraceA ρ := by
    ext i j
    simp only [ptraceB_apply (ptraceB _), ptraceA_apply, swapped, Prod.swap_prod_mk]
  have right := pure_triangle k hk φ norm'
  rw [redA, redB, same, env] at right
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end FromAxioms.Entanglement
