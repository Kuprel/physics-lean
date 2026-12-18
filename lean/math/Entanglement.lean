import math.ConditionalInformation
import math.Universal

/-!
# Purification and the entropy triangle inequality

A vector on a product is also a rectangular matrix of amplitudes. Its two
reduced states have the same characteristic roots after zeros are removed.
For any purification of a mixed pair we compute the exact deficit in the
entropy triangle inequality. It is the smaller of the mutual informations
between each subsystem and the purifying system.
-/

namespace Theory.Entanglement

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

open ConditionalInformation
open scoped Kronecker

/-- Keep B and the purifying system C, tracing out A. -/
noncomputable def withEnvironment (ψ : (A × B) × C → ℂ) : Matrix (B × C) (B × C) ℂ :=
  let φ : A × (B × C) → ℂ := fun x => ψ ((x.1, x.2.1), x.2.2)
  ptraceA (ketbra φ φ)

def swapInput (ψ : (A × B) × C → ℂ) (x : (B × A) × C) := ψ (x.1.swap, x.2)

variable (ψ : (A × B) × C → ℂ)

omit [DecidableEq B] [DecidableEq C] in
theorem withEnvironment_pos : (withEnvironment ψ).PosSemidef :=
  ptraceA_posSemidef (ketbra_posSemidef _)

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [Fintype C] in
theorem environment_reduce :
    ptraceA (withEnvironment ψ) = ptraceA (ketbra ψ ψ) := by
  ext i j
  simp only [withEnvironment, ptraceA_apply, Fintype.sum_prod_type, ketbra_apply]
  rw [Finset.sum_comm]

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem withEnvironment_trace (norm : star ψ ⬝ᵥ ψ = 1) : (withEnvironment ψ).trace = 1 := by
  rw [← ptraceA_trace, environment_reduce, ptraceA_trace, ketbra_trace, norm]

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [Fintype C] in
theorem swap_environment :
    ptraceA (ketbra (swapInput ψ) (swapInput ψ)) = ptraceA (ketbra ψ ψ) := by
  ext i j
  simp only [ptraceA_apply, Fintype.sum_prod_type, ketbra_apply, swapInput, Prod.swap_prod_mk]
  rw [Finset.sum_comm]

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem swap_norm (norm : star ψ ⬝ᵥ ψ = 1) : star (swapInput ψ) ⬝ᵥ swapInput ψ = 1 := by
  rw [← ketbra_trace, ← ptraceA_trace, swap_environment, ptraceA_trace, ketbra_trace, norm]

/-- For pure ABC the oriented triangle deficit is I(B : C).
No normalization or sign restriction on k is needed for the identity. -/
theorem complement_info (k : ℝ) :
    mutualInformation k (withEnvironment ψ) =
      vonNeumann k (ptraceA (ptraceB (ketbra ψ ψ))) + vonNeumann k (ptraceA (ketbra ψ ψ)) -
        vonNeumann k (ptraceB (ptraceB (ketbra ψ ψ))) := by
  let φ : A × (B × C) → ℂ := fun x => ψ ((x.1, x.2.1), x.2.2)
  have redA : ptraceB (ptraceB (ketbra ψ ψ)) = ptraceB (ketbra φ φ) := by
    ext i j
    simp only [ptraceB_apply, Fintype.sum_prod_type, ketbra_apply, φ]
  have redB : ptraceA (ptraceB (ketbra ψ ψ)) = ptraceB (withEnvironment ψ) := by
    ext i j
    simp only [ptraceA_apply, ptraceB_apply, ketbra_apply, withEnvironment]
    rw [Finset.sum_comm]
  rw [mutualInformation, environment_reduce, redA, redB, pure_reduced_entropy]
  rfl

/-- For pure ABC, S(A) = S(BC) ≤ S(B) + S(C). -/
theorem pure_triangle (k : ℝ) (hk : 0 < k) (ψ : (A × B) × C → ℂ)
    (norm : star ψ ⬝ᵥ ψ = 1) :
    vonNeumann k (ptraceB (ptraceB (ketbra ψ ψ))) ≤
      vonNeumann k (ptraceA (ptraceB (ketbra ψ ψ))) + vonNeumann k (ptraceA (ketbra ψ ψ)) := by
  rw [← sub_nonneg, ← complement_info]
  exact mutual_nonneg k hk (withEnvironment_pos ψ) (withEnvironment_trace ψ norm)

variable {ρ : Matrix (A × B) (A × B) ℂ}

/-- The minimum automatically chooses the side with smaller entropy.
The value is independent of the choice and dimension of the purification. -/
theorem triangle_gap (k : ℝ) (red : ptraceB (ketbra ψ ψ) = ρ) :
    vonNeumann k ρ - |vonNeumann k (ptraceB ρ) - vonNeumann k (ptraceA ρ)| =
      min (mutualInformation k (withEnvironment ψ))
        (mutualInformation k (withEnvironment (swapInput ψ))) := by
  have redA : ptraceA (ptraceB (ketbra (swapInput ψ) (swapInput ψ))) = ptraceB ρ := by
    rw [← red]
    rfl
  have redB : ptraceB (ptraceB (ketbra (swapInput ψ) (swapInput ψ))) = ptraceA ρ := by
    rw [← red]
    rfl
  rw [complement_info, complement_info, redA, redB, swap_environment,
    ← pure_reduced_entropy k ψ, red]
  rcases le_total (vonNeumann k (ptraceB ρ)) (vonNeumann k (ptraceA ρ)) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_right (by linarith)]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_left (by linarith)]
    ring

/-- **Araki-Lieb inequality.** The difference between the entropies of
the two parts is at most the entropy of the whole. -/
theorem araki_lieb (k : ℝ) (hk : 0 < k) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    |vonNeumann k (ptraceB ρ) - vonNeumann k (ptraceA ρ)| ≤ vonNeumann k ρ := by
  obtain ⟨φ, norm, red⟩ := purification hρ ht
  rw [← sub_nonneg, triangle_gap φ k red]
  exact le_min (mutual_nonneg k hk (withEnvironment_pos φ) (withEnvironment_trace φ norm))
    (mutual_nonneg k hk (withEnvironment_pos _) (withEnvironment_trace _ (swap_norm φ norm)))

/-- A product state across the indicated cut. -/
def IndependentPair (σ : Matrix (A × B) (A × B) ℂ) : Prop :=
  σ = ptraceB σ ⊗ₖ ptraceA σ

theorem mutual_zero_iff (k : ℝ) (hk : 0 < k) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    mutualInformation k ρ = 0 ↔ IndependentPair ρ := by
  rw [mutualInformation, sub_eq_zero, eq_comm]
  exact vonNeumann_subadd_eq_iff k hk hρ ht

/-- Equality holds exactly when the purifying system is independent
of at least one side, for any given purification. -/
theorem araki_lieb_eq_iff (k : ℝ) (hk : 0 < k) (norm : star ψ ⬝ᵥ ψ = 1)
    (red : ptraceB (ketbra ψ ψ) = ρ) :
    |vonNeumann k (ptraceB ρ) - vonNeumann k (ptraceA ρ)| = vonNeumann k ρ ↔
      IndependentPair (withEnvironment ψ) ∨ IndependentPair (withEnvironment (swapInput ψ)) := by
  rw [eq_comm, ← sub_eq_zero, triangle_gap ψ k red,
    ← mutual_zero_iff k hk (withEnvironment_pos ψ) (withEnvironment_trace ψ norm),
    ← mutual_zero_iff k hk (withEnvironment_pos _) (withEnvironment_trace _ (swap_norm ψ norm))]
  have a := mutual_nonneg k hk (withEnvironment_pos ψ) (withEnvironment_trace ψ norm)
  have b := mutual_nonneg k hk (withEnvironment_pos _) (withEnvironment_trace _ (swap_norm ψ norm))
  constructor
  · intro h
    rcases min_choice (mutualInformation k (withEnvironment ψ))
        (mutualInformation k (withEnvironment (swapInput ψ))) with h'|h'
    · exact Or.inl (h'.symm.trans h)
    · exact Or.inr (h'.symm.trans h)
  · rintro (h|h)
    · rw [h, min_eq_left b]
    · rw [h, min_eq_right a]

end Theory.Entanglement
