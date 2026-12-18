import math.YukawaSimple

/-!
# Unitary congruence for complex symmetric matrices of simple singular spectrum
-/
namespace Theory.Majorana
noncomputable section
open Matrix YukawaSpectrum MassRephasing
open scoped ComplexConjugate

variable {n : ℕ} {M : Mat n}

theorem conjugate_unitary {U : Mat n} (h : Uᴴ * U = 1) : (Uᵀᴴ)ᴴ * Uᵀᴴ = 1 := by
  rw [conjTranspose_conjTranspose, transpose_conjTranspose, ← conjTranspose_transpose,
    ← transpose_mul, h, transpose_one]

/-- Symmetry turns a singular basis pair into a second pair with
the two conjugate bases exchanged. -/
def reversePair (h : Mᵀ = M) (b : BasisPair M) : BasisPair M where
  L := b.Rᵀᴴ
  R := b.Lᵀᴴ
  left := conjugate_unitary b.right
  right := conjugate_unitary b.left
  diag := by
    have hd := congrArg transpose b.diag
    rw [transpose_mul, transpose_mul, h, diagonal_transpose] at hd
    rw [conjTranspose_conjTranspose, Matrix.mul_assoc, transpose_conjTranspose,
      ← conjTranspose_transpose]
    exact hd

theorem roots {p : Fin n → ℂ} (hp : Phases p) :
    ∃ z : Fin n → ℂ, Phases z ∧ ∀ i, z i ^ 2 = p i := by
  choose z hz using fun i => IsAlgClosed.exists_pow_nat_eq (p i) (by decide : 0 < 2)
  refine ⟨z, ?_, hz⟩
  intro i
  have h := congrArg norm (hz i)
  rw [norm_pow, hp i] at h
  nlinarith [norm_nonneg (z i)]

/-- The square roots of the relative phases choose a single unitary
basis for the congruence. The diagonal consists of the singular values. -/
theorem takagi (h : Mᵀ = M) (hs : Function.Injective (singular M)) :
    ∃ U : Mat n, Uᴴ * U = 1 ∧ Uᵀ * M * U = diagonal (fun i => (singular M i : ℂ)) := by
  obtain ⟨b⟩ := svd M
  obtain ⟨p,hp,he⟩ := freedom b (reversePair h b) (simple_squared hs)
  change b.Rᵀᴴ = b.L * diagonal p at he
  have ht := congrArg conjTranspose he
  rw [conjTranspose_conjTranspose, conjTranspose_mul, diagonal_conjTranspose] at ht
  obtain ⟨z,hz,hz2⟩ := roots hp
  have e : diagonal z * diagonal (star p) = diagonal (star z) := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    rw [Pi.star_apply, Pi.star_apply, ← hz2, star_pow, sq, ← mul_assoc,
      MassRephasing.cancel (hz i), one_mul]
  let c := rephase b hz
  have eq : c.Rᵀ = c.Lᴴ := by
    simp only [c, rephase, transpose_mul, diagonal_transpose, ht, conjTranspose_mul,
      diagonal_conjTranspose, ← Matrix.mul_assoc, e]
  exact ⟨c.R, c.right, by rw [eq]; exact c.diag⟩
theorem coupled {U : Mat n} (hu : Uᴴ * U = 1)
    (hd : Uᵀ * M * U = diagonal (fun i => (singular M i : ℂ))) :
    M * U = Uᵀᴴ * diagonal (fun i => (singular M i : ℂ)) ∧
    Mᴴ * Uᵀᴴ = U * diagonal (fun i => (singular M i : ℂ)) := by
  have hc := mul_eq_one_comm.mp (conjugate_unitary hu)
  rw [conjTranspose_conjTranspose] at hc
  constructor
  · rw [← hd, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc, Matrix.one_mul]
  · have e := congrArg conjTranspose hd
    rw [conjTranspose_mul, conjTranspose_mul, diagonal_conjTranspose] at e
    simp only [Pi.star_def, Complex.star_def, Complex.conj_ofReal] at e
    rw [← e, ← Matrix.mul_assoc, mul_eq_one_comm.mp hu, Matrix.one_mul]


end
end Theory.Majorana
