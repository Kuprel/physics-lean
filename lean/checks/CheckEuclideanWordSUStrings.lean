import math.EuclideanWordSUStrings

/-!
# Checks for the string limit of SU(N) gauge theory on a torus

The examples evaluate the SU(N) Casimir on the fundamental, adjoint and determinant
representations of SU(3) and on the fundamental of SU(2), check the SU(2) case against the
energies of rows 7f, 7j and 7k, and restate the large-`N` limit at `t = 1`. The axiom reports cover
the main steps.
-/

open Theory.EuclideanWord Theory.EuclideanWord.Strings
open Filter Topology
open scoped Nat Real

/-- The fundamental representation of SU(3) has Casimir `(N² - 1)/N = 8/3`. -/
example : casimirSU 3 ![1, 0, 0] = 8 / 3 := by
  have h1 : casimir 3 ![1, 0, 0] = 3 := by simp [casimir, Fin.sum_univ_succ]
  have h2 : ∑ i, (![1, 0, 0] : Fin 3 → ℤ) i = 1 := by simp [Fin.sum_univ_succ]
  rw [casimirSU, h1, h2]
  norm_num

/-- The adjoint representation of SU(3) has Casimir `2N = 6`, as for U(3). -/
example : casimirSU 3 ![2, 1, 0] = 6 := by
  have h1 : casimir 3 ![2, 1, 0] = 9 := by simp [casimir, Fin.sum_univ_succ]
  have h2 : ∑ i, (![2, 1, 0] : Fin 3 → ℤ) i = 3 := by simp [Fin.sum_univ_succ]
  rw [casimirSU, h1, h2]
  norm_num

/-- The determinant is the trivial representation of SU(3). -/
example : casimirSU 3 ![1, 1, 1] = 0 := by
  have h1 : casimir 3 ![1, 1, 1] = 3 := by simp [casimir, Fin.sum_univ_succ]
  have h2 : ∑ i, (![1, 1, 1] : Fin 3 → ℤ) i = 3 := by simp [Fin.sum_univ_succ]
  rw [casimirSU, h1, h2]
  norm_num

/-- The fundamental representation of SU(2), spin one half, has Casimir `3/2`: `j(j+2)/2` at
`j = 1`. -/
example : casimirSU 2 ![1, 0] = 3 / 2 := by
  have h1 : casimir 2 ![1, 0] = 2 := by simp [casimir, Fin.sum_univ_succ]
  have h2 : ∑ i, (![1, 0] : Fin 2 → ℤ) i = 1 := by simp [Fin.sum_univ_succ]
  rw [casimirSU, h1, h2]
  norm_num

/-- For `N = 2` Migdal's sum is the torus partition function of the SU(2) theory at `τ = t/4`. -/
example (t : ℝ) : torusZSU 2 t = ∑' j : ℕ, Real.exp (-(t / 4 * ((j : ℝ) * (j + 2) / 2))) :=
  torusZSU_two t

/-- Migdal's sum for SU(3) converges. -/
example : Summable fun w : {w : Weight 3 // entry w.1 (3 - 1) = 0} =>
    Real.exp (-(1 / (2 * (3 : ℕ)) * casimirSU 3 w.1.1)) :=
  torusZSU_summable (by norm_num) one_pos

/-- The large-`N` limit at `t = 1`: two free chiral bosons. -/
example : Tendsto (fun N => torusZSU N 1) atTop
    (𝓝 ((Theory.ThermalCircle.euler (1 / 2))⁻¹ ^ 2)) :=
  torusZSU_tendsto one_pos

/-- Gross–Taylor for SU(N) at `t = 1`: free strings of tension `λ/2` in two orientations. -/
example : Tendsto (fun N => torusZSU N 1) atTop
    (𝓝 ((∑' n : ℕ, (Nat.card {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) // Commute p.1 p.2} :
        ℝ) / n ! * Real.exp (-(1 / 2)) ^ n) ^ 2)) :=
  gross_taylor_SU one_pos

#print axioms Strings.casimirN_shift
#print axioms Strings.casimirSUseq_shift
#print axioms Strings.casimirSU_lower
#print axioms Strings.diagMap_injective
#print axioms Strings.torusZSU_eq
#print axioms Strings.summandSU_le
#print axioms Strings.summandSU_tendsto
#print axioms Strings.limitSU_tsum
#print axioms Strings.torusZSU_summable
#print axioms Strings.torusZSU_tendsto
#print axioms Strings.gross_taylor_SU
#print axioms Strings.torusZSU_two
