import FromAxioms.PacketGibbs

/-!
# Global output entropy and worst-case local trace distance

Both quantities are computed on the output of the encoder. The local test
ranges over density matrices and subsets of positions, including scattered
positions. Entropy is in nats.
-/

namespace FromAxioms.RadiationState
open Matrix PacketCode PacketGibbs Shannon TraceDistance
open scoped ComplexOrder
noncomputable section

variable {I R : Type} [Fintype I] [Fintype R] [DecidableEq I] [DecidableEq R]

omit [DecidableEq R] in
/-- Unitarity onto the image suffices. There is no uniform prior on inputs. -/
theorem preserves (V : Matrix R I ℂ) (hV : Vᴴ * V = 1) (ψ φ : I → ℂ) :
    star (V *ᵥ ψ) ⬝ᵥ V *ᵥ φ = star ψ ⬝ᵥ φ := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hV, one_mulVec]

private theorem pure_entropy (φ : R → ℂ) (hu : star φ ⬝ᵥ φ = 1) :
    vonNeumann 1 (vecMulVec φ (star φ)) = 0 := by
  have hp := posSemidef_vecMulVec_self_star φ
  have proj : IsIdempotentElem (vecMulVec φ (star φ)) := by
    rw [IsIdempotentElem, vecMulVec_mul_vecMulVec, hu, one_smul]
  rw [vonNeumann_eq_shannon _ hp, shannon]
  have zero (i : R) : hp.isHermitian.eigenvalues i * Real.log (hp.isHermitian.eigenvalues i) = 0 := by
    have mem : (hp.isHermitian.eigenvalues i : ℂ) ∈ spectrum ℂ (vecMulVec φ (star φ)) := by
      rw [hp.isHermitian.spectrum_eq_image_range]
      exact ⟨_, ⟨i, rfl⟩, rfl⟩
    have h := proj.spectrum_subset ℂ mem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero,
      Complex.ofReal_eq_one] at h
    rcases h with h|h <;> simp [h]
  simp [zero]

/-- The output state under the same conjugation used for mixed inputs. -/
theorem pure_output (V : Matrix R I ℂ) (hV : Vᴴ * V = 1) (ψ : I → ℂ)
    (hu : star ψ ⬝ᵥ ψ = 1) :
    vonNeumann 1 (V * vecMulVec ψ (star ψ) * Vᴴ) = 0 := by
  rw [mul_vecMulVec, vecMulVec_mul, ← star_mulVec]
  exact pure_entropy _ ((preserves V hV ψ ψ).trans hu)

def maxEntropy (V : Matrix R I ℂ) :=
  sSup {r : ℝ | ∃ ψ : I → ℂ, star ψ ⬝ᵥ ψ = 1 ∧
    r = vonNeumann 1 (V * vecMulVec ψ (star ψ) * Vᴴ)}

private theorem zero_sup {A : Set ℝ} (h : ∀ r ∈ A, r = 0) : sSup A = 0 := by
  by_cases ha : A.Nonempty
  · rw [Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨ha,h⟩, csSup_singleton]
  · rw [Set.not_nonempty_iff_eq_empty.mp ha, Real.sSup_empty]

theorem maxEntropy_zero (V : Matrix R I ℂ) (hV : Vᴴ * V = 1) :
    maxEntropy V = 0 := by
  apply zero_sup
  rintro _ ⟨ψ, hu, rfl⟩
  exact pure_output V hV ψ hu

private theorem distance_zero {ρ σ : Matrix R R ℂ} (hp : ρ.PosSemidef)
    (hq : σ.PosSemidef) (ht : σ.trace = 1) (he : ρ = σ) : distance hp hq = 0 := by
  subst ρ
  obtain ⟨U,h⟩ := attained hp hq ht ht
  simp [← h, ClassicalContinuity.variation]

variable {n : ℕ} {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
variable (V : Matrix (Fin n → B) I ℂ) (E : Fin n → B → ℝ) (T : Fin n → ℝ)

omit [DecidableEq I] [Nonempty B] [DecidableEq B] in
theorem positive (s : Finset (Fin n)) {ρ : Matrix I I ℂ} (hp : ρ.PosSemidef) :
    (marginal s (V * ρ * Vᴴ)).PosSemidef := by
  classical
  exact Composite.ptraceB_posSemidef ((hp.mul_mul_conjTranspose_same V).submatrix _)

/-- Supremum of half the trace norm of the actual marginal difference. -/
def error (k : ℕ) := sSup {r : ℝ | ∃ s : Finset (Fin n), s.card = k ∧
  ∃ ρ : Matrix I I ℂ, ∃ hp : ρ.PosSemidef, ρ.trace = 1 ∧
    r = distance (positive V s hp) (product_state E T s).1}

omit [DecidableEq I] in
theorem error_zero (k : ℕ)
    (h : ∀ s : Finset (Fin n), s.card = k → ∀ ρ : Matrix I I ℂ, ρ.trace = 1 →
      marginal s (V * ρ * Vᴴ) = product E T s) :
    error V E T k = 0 := by
  apply zero_sup
  rintro _ ⟨s,hs,ρ,hp,ht,rfl⟩
  exact distance_zero _ _ (product_state E T s).2 (h s hs ρ ht)

end
end FromAxioms.RadiationState
