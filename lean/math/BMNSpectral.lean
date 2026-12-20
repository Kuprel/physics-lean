import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.LinearCombination

/-!
# A spectral error bound from the norm of a residual
-/
namespace Theory.PlaneWave
noncomputable section
set_option autoImplicit false

open Finset Module
open scoped RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem spectral_error {A : V →ₗ[ℝ] V} (hA : A.IsSymmetric)
    {u : V} (hu : u ≠ 0) (a : ℝ) :
    ∃ (b : ℝ) (v : V), v ≠ 0 ∧ A v = b • v ∧
      |b-a| * ‖u‖ ≤ ‖A u - a • u‖ := by
  let n := finrank ℝ V
  let e := hA.eigenvectorBasis (rfl : finrank ℝ V = n)
  let values := hA.eigenvalues (rfl : finrank ℝ V = n)
  have eig (k : Fin n) : A (e k) = values k • e k := by
    simp [e,values]
  have active : (univ : Finset (Fin n)).Nonempty := by
    by_contra h
    have z : (univ : Finset (Fin n)) = ∅ := not_nonempty_iff_eq_empty.mp h
    have s := e.sum_repr u
    rw [z,sum_empty] at s
    exact hu s.symm
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun k => |values k - a|) active
  refine ⟨values i,e i,e.orthonormal.ne_zero i,eig i,?_⟩
  have proj (k : Fin n) : ⟪e k,A u - a • u⟫ = (values k-a)*⟪e k,u⟫ := by
    rw [inner_sub_right,← hA (e k) u,eig,real_inner_smul_left,real_inner_smul_right,sub_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,← e.sum_sq_inner_right u,← e.sum_sq_inner_right (A u - a • u),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  rw [proj,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact (pow_le_pow_left₀ (abs_nonneg _) (hi k hk) 2).trans_eq (sq_abs _)

end
end Theory.PlaneWave
