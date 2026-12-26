import math.LorentzDual

/-!
# Pauli–Lubanski operators in the induced representation

The four components need not commute. The invariant uses their ordered
products and transforms by the Lorentz metric identity.
-/
namespace Theory.PauliLubanski
open Complex
noncomputable section

open Matrix
variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- Raising the index with diag(1,−1,−1,−1). -/
def component (A : Four →ₗ[ℝ] R) (i : Fin 4) : R := sign i • A (e i)

def square (A : Four →ₗ[ℝ] R) := ∑ i, sign i • (A (e i) * A (e i))

theorem square_eq (A : Four →ₗ[ℝ] R) :
    square A = component A 0 * component A 0 - component A 1 * component A 1 -
      component A 2 * component A 2 - component A 3 * component A 3 := by
  simp [component,square,sign,Fin.sum_univ_four]
  abel

theorem expand (A : Four →ₗ[ℝ] R) (v : Four) : A v = ∑ i, v i • A (e i) := by
  simp_rw [← map_smul,← map_sum]
  rw [show (∑ i, v i • e i) = v by
    funext j; simp [e,Finset.sum_apply,Pi.single_apply]]

theorem rows {L : Mat} (h : Frame L) (i j : Fin 4) :
    ∑ k, sign k * (L i k * L j k) = if i = j then sign i else 0 := by
  have hM : metric * metric = 1 := by
    rw [metric,diagonal_mul_diagonal]
    ext i j
    by_cases hi : i = j
    · subst j
      fin_cases i <;> simp [sign]
    simp [hi,Matrix.one_apply]
  have eq : L * metric * Lᵀ = metric := by
    have u : (metric * Lᵀ * metric) * L = 1 := by
      rw [Matrix.mul_assoc metric,Matrix.mul_assoc metric,h.metric_eq,hM]
    have v := mul_eq_one_comm.mp u
    calc
      L * metric * Lᵀ = (L * (metric * Lᵀ * metric)) * metric := by
        simp only [Matrix.mul_assoc,hM,Matrix.mul_one]
      _ = metric := by rw [v,one_mul]
  have he := congrArg (fun M : Mat => M i j) eq
  change (L * metric * Lᵀ) i j = metric i j at he
  rw [Matrix.mul_apply] at he
  simp only [metric,mul_diagonal,transpose_apply,diagonal_apply] at he
  convert! he using 1
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem square_invariant {L : Mat} (h : Frame L) {A B : Four →ₗ[ℝ] R}
    (he : ∀ x, B (L *ᵥ x) = A x) : square A = square B := by
  have e' (k : Fin 4) : A (e k) = ∑ i, L i k • B (e i) := by
    rw [← he,expand B (L *ᵥ e k)]
    simp [e]
  calc
    square A = ∑ k, ∑ i, ∑ j,
        (sign k * (L i k * L j k)) • (B (e i) * B (e j)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [e',Finset.sum_mul]
      simp only [Finset.mul_sum,Finset.smul_sum,smul_mul_assoc,mul_smul_comm,smul_smul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_comm (L j k)]
    _ = ∑ i, ∑ j, (∑ k, sign k * (L i k * L j k)) • (B (e i) * B (e j)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [Finset.sum_smul]
    _ = square B := by simp [rows h,ite_smul,square]

theorem dual_add (p t u : Four) : dual p (t+u) = dual p t + dual p u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dual,lie] <;> ring

theorem dual_smul (p : Four) (c : ℝ) (t : Four) : dual p (c • t) = c • dual p t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dual,lie] <;> ring

/-- An arbitrary linear extension of the infinitesimal action on the
stabilizer. Only values on the stabilizer algebra enter the result. -/
abbrev Differential (R : Type*) [Ring R] [Algebra ℝ R] := Mat →ₗ[ℝ] R

def reference (k : Four) (D : Differential R) : Four →ₗ[ℝ] R where
  toFun t := D (dual k t)
  map_add' t u := by rw [dual_add,map_add]
  map_smul' c t := by rw [dual_smul,map_smul]; rfl

/-- The contraction of W with t in the induced representation. At p
the little generator is dual p t, expressed in the chosen reference
frame by conjugation. -/
def response (p : Four) (L : Mat) (D : Differential R) : Four →ₗ[ℝ] R where
  toFun t := D (L⁻¹ * dual p t * L)
  map_add' t u := by rw [dual_add,Matrix.mul_add,Matrix.add_mul,map_add]
  map_smul' c t := by rw [dual_smul,Matrix.mul_smul,Matrix.smul_mul,map_smul]; rfl

theorem transport {L : Mat} (h : Frame L) (D : Differential R) (k t : Four) :
    response (L *ᵥ k) L D (L *ᵥ t) = reference k D t := by
  change D (L⁻¹ * dual _ _ * L) = D _
  rw [h.conjugate]

theorem invariant {L : Mat} (h : Frame L) (D : Differential R) (k : Four) :
    square (response (L *ᵥ k) L D) = square (reference k D) :=
  (square_invariant h (transport h D k)).symm

end
end Theory.PauliLubanski
