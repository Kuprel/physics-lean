import math.RenyiQuantum

/-!
# Petz overlaps of arbitrary finite-dimensional states

Both states may have a kernel. The spectral sum retains a full
column normalization, which limits the contribution of a single
small eigenvalue to the affinity.
-/
namespace Theory.OverlapDimension
noncomputable section
set_option autoImplicit false

open Real Finset
open scoped Classical

open Matrix StrongSubadditivity RenyiRange
open scoped ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ : Matrix ι ι ℂ}

theorem unitary_column (U : Matrix ι ι ℂ) (d : Uᴴ * U = 1) (j : ι) :
    ∑ i, Complex.normSq (U i j) = 1 := by
  have e := congrArg (fun X : Matrix ι ι ℂ => (X j j).re) d
  simpa only [Matrix.mul_apply,conjTranspose_apply,Complex.star_def,
    show ∀ x : ℂ, (starRingEnd ℂ) x*x = (Complex.normSq x : ℂ) from
      fun x => (mul_comm _ _).trans (Complex.mul_conj x),
    Complex.re_sum,Complex.ofReal_re,Matrix.one_apply_eq,Complex.one_re] using e

theorem eigen_mass (p : ρ.PosSemidef) (t : ρ.trace = 1) :
    ∑ i, p.isHermitian.eigenvalues i = 1 := by
  rw [p.isHermitian.trace_eq_sum_eigenvalues] at t
  change ∑ i, (p.isHermitian.eigenvalues i : ℂ) = 1 at t
  rw [← Complex.ofReal_sum] at t
  exact_mod_cast t

theorem eig_sum (p : ρ.PosSemidef) (q : σ.PosSemidef) (t : ρ.trace = 1) (u : σ.trace = 1) :
    ∃ (P Q : ι → ℝ) (W : ι → ι → ℝ), (∀ i, 0 ≤ P i) ∧ (∀ i, 0 ≤ Q i) ∧
      (∑ i, P i) = 1 ∧ (∑ i, Q i) = 1 ∧
      (∀ i j, 0 ≤ W i j) ∧ (∀ j, ∑ i, W i j = 1) ∧
      ∀ g h : ℝ → ℝ, (cfc g ρ * cfc h σ).trace.re =
        ∑ j, ∑ i, W i j*(g (P i)*h (Q j)) := by
  let U : Matrix ι ι ℂ := p.isHermitian.eigenvectorUnitary
  let V : Matrix ι ι ℂ := q.isHermitian.eigenvectorUnitary
  have l : U * Uᴴ = 1 := Unitary.coe_mul_star_self p.isHermitian.eigenvectorUnitary
  have r : Vᴴ * V = 1 := Unitary.coe_star_mul_self q.isHermitian.eigenvectorUnitary
  have k : (rot U V 1)ᴴ * rot U V 1 = 1 := by
    rw [rot,Matrix.mul_one,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.mul_assoc,← Matrix.mul_assoc U Uᴴ,l,Matrix.one_mul,r]
  refine ⟨p.isHermitian.eigenvalues,q.isHermitian.eigenvalues,
    fun i j => Complex.normSq (rot U V 1 i j),p.eigenvalues_nonneg,q.eigenvalues_nonneg,
    eigen_mass p t,eigen_mass q u,fun _ _ => Complex.normSq_nonneg _,unitary_column _ k,
    fun g h => ?_⟩
  rw [p.isHermitian.cfc_eq,q.isHermitian.cfc_eq,Finset.sum_comm]
  have z := trace_weights U V (Unitary.coe_mul_star_self q.isHermitian.eigenvectorUnitary) r
    (g ∘ p.isHermitian.eigenvalues) (h ∘ q.isHermitian.eigenvalues)
  refine z.trans ?_
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply]
  ring

def fourth (a : ℝ) := a ^ (1/4 : ℝ)

theorem fourth_prop {a : ℝ} (p : 0 ≤ a) : 0 ≤ fourth a ∧ (fourth a)^4 = a ∧
    (fourth a)^2 = √a ∧ (fourth a)^3 = a^(3/4:ℝ) := by
  unfold fourth
  refine ⟨Real.rpow_nonneg p _,?_,?_,?_⟩
  · rw [← Real.rpow_mul_natCast p]
    norm_num
  · rw [← Real.rpow_mul_natCast p,Real.sqrt_eq_rpow]
    norm_num
  rw [← Real.rpow_mul_natCast p]
  norm_num

end
end Theory.OverlapDimension
