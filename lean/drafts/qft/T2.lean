import Mathlib
open Matrix
variable {X : Type*} [Fintype X] [DecidableEq X]
example (K : Matrix X X ℝ) (hK : K.PosDef) :
    ∃ (O : Matrix X X ℝ) (ω : X → ℝ), Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧ (∀ k, 0 < ω k) ∧
      K = O * Matrix.diagonal (fun k => ω k ^ 2) * Oᵀ := by
  have hH := hK.isHermitian
  refine ⟨(hH.eigenvectorUnitary : Matrix X X ℝ), fun k => √(hH.eigenvalues k), ?_, ?_, ?_, ?_⟩
  · have := (Matrix.mem_unitaryGroup_iff').1 hH.eigenvectorUnitary.2
    simpa [Matrix.star_eq_conjTranspose] using this
  · have := (Matrix.mem_unitaryGroup_iff).1 hH.eigenvectorUnitary.2
    simpa [Matrix.star_eq_conjTranspose] using this
  · intro k
    exact Real.sqrt_pos.2 (hK.eigenvalues_pos k)
  · have h := hH.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply] at h
    have e : (fun k => √(hH.eigenvalues k) ^ 2) = hH.eigenvalues := by
      funext k
      exact Real.sq_sqrt (hK.eigenvalues_pos k).le
    have e2 : (RCLike.ofReal ∘ hH.eigenvalues : X → ℝ) = hH.eigenvalues := by
      funext k
      simp
    rw [e2, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    rw [e]
    exact h
