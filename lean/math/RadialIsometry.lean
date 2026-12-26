import math.FockCommutator
import math.OscillatorRadial

/-!
# Fock inner products on the two sides of diagonal restriction

The matrix and eigenvalue polynomials carry their own factorial weights.
Restriction followed by the Slater determinant preserves all inner
products of invariant polynomials up to the squared norm of that
determinant. This includes products of arbitrarily many traces.
-/
namespace Theory.MatrixOscillator
noncomputable section
set_option autoImplicit false
open MvPolynomial CompletedFock
open scoped InnerProductSpace

section Grades
variable {ι : Type} [Fintype ι] {k : ℕ} {u : Poly ι}

theorem overlap_part (hu : u.IsHomogeneous k) (v : Poly ι) :
    ⟪embed u, embed v⟫_ℂ = ⟪embed u, embed (homogeneousComponent k v)⟫_ℂ := by
  classical
  rw [← homogeneousComponent_eq_self hu]
  clear hu
  induction u using MvPolynomial.induction_on' with
  | add f g hf hg => simp only [map_add, inner_add_left, hf, hg]
  | monomial s a =>
    rw [homogeneousComponent_of_mem (isHomogeneous_monomial _ rfl)]
    split
    · next e =>
      rw [against_monomial, against_monomial, coeff_homogeneousComponent, ite_eq_left e.symm]
    · simp

theorem overlap_product (hu : u.IsHomogeneous k) (v : Poly ι) :
    ⟪embed u, embed (v * u)⟫_ℂ = constantCoeff v * ⟪embed u, embed u⟫_ℂ := by
  classical
  have e : homogeneousComponent k (v * u) = constantCoeff v • u := by
    induction v using MvPolynomial.induction_on' with
    | add f g hf hg => rw [add_mul, map_add, map_add, add_smul, hf, hg]
    | monomial s a =>
      by_cases z : s = 0
      · subst s
        rw [show monomial 0 a = C a by rfl, homogeneousComponent_C_mul,
          homogeneousComponent_eq_self hu, constantCoeff_C, MvPolynomial.smul_eq_C_mul]
      · rw [homogeneousComponent_of_mem ((isHomogeneous_monomial _ rfl).mul hu),
          constantCoeff_monomial, ite_eq_right z, zero_smul]
        exact ite_eq_right (by simpa [Finsupp.degree_eq_zero_iff] using z)
  rw [overlap_part hu, e, map_smul, inner_smul_right]

theorem vacuum (v : Poly ι) : ⟪embed (1 : Poly ι), embed v⟫_ℂ = constantCoeff v := by
  rw [show (1 : Poly ι) = monomial 0 1 by rfl, against_monomial, constantCoeff_eq]
  simp [weight]

end Grades

variable {n : ℕ} {f g : Poly (Entry n)}

theorem restrict_constant (f : Poly (Entry n)) : constantCoeff (restrict f) = constantCoeff f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [restrict]
  | add f g hf hg => simp [hf, hg]
  | mul_X f a h =>
    rcases a with ⟨i,j⟩
    simp [restrict_X, apply_ite constantCoeff]

theorem Invariant.sub (hf : Invariant f) (hg : Invariant g) : Invariant (f-g) :=
  fun i j => by rw [map_sub, hf, hg, sub_zero]

theorem radial_mul (f g : Poly (Entry n)) : radial (f * g) = restrict f * radial g := by
  rw [radial, radial, map_mul, mul_assoc]

theorem radial_sub (f g : Poly (Entry n)) : radial (f-g) = radial f - radial g := by
  rw [radial, radial, radial, map_sub, sub_mul]

theorem iter_radial (hf : Invariant f) (hg : Invariant g) (k : ℕ) :
    Invariant (iter Prod.swap k f g) ∧
    radial (iter Prod.swap k f g) = iter id k (restrict f) (radial g) := by
  induction k generalizing g with
  | zero => exact ⟨hf.mul hg, radial_mul f g⟩
  | succ k ih =>
    obtain ⟨hi,ei⟩ := ih hg
    obtain ⟨hj,ej⟩ := ih hg.laplacian
    refine ⟨hi.laplacian.sub hj, ?_⟩
    rw [iter_succ, radial_sub, radial_lap hi, ei, ej, radial_lap hg, iter_succ]

theorem sea_overlap (f : Poly (Entry n)) :
    ⟪embed (sea n), embed (radial f)⟫_ℂ =
      ⟪embed (1 : Poly (Entry n)), embed f⟫_ℂ * ⟪embed (sea n), embed (sea n)⟫_ℂ := by
  rw [radial, overlap_product (sea_homogeneous n), restrict_constant, vacuum]

theorem homogeneous_inner (hf : Invariant f) (hg : Invariant g)
    {k : ℕ} (h : f.IsHomogeneous k) :
    ⟪embed (radial f), embed (radial g)⟫_ℂ =
      ⟪embed f, embed g⟫_ℂ * ⟪embed (sea n), embed (sea n)⟫_ℂ := by
  have hi := (leading (e := id) (fun _ => rfl) (restrict_homogeneous h)).2
    (sea n) (radial g)
  have hj := (leading (e := Prod.swap) (fun _ => rfl) h).2 1 g
  rw [mul_one] at hj
  apply mul_left_cancel₀ (scale_ne k)
  rw [← mul_assoc, ← hj, ← sea_overlap, (iter_radial hf.dagger_swap hg k).2,
    restrict_dagger, hi]
  rfl

theorem radial_inner (hf : Invariant f) (hg : Invariant g) :
    ⟪embed (radial f), embed (radial g)⟫_ℂ =
      ⟪embed f, embed g⟫_ℂ * ⟪embed (sea n), embed (sea n)⟫_ℂ := by
  have add : radial (∑ k ∈ Finset.range (f.totalDegree + 1), homogeneousComponent k f) =
      ∑ k ∈ Finset.range (f.totalDegree + 1), radial (homogeneousComponent k f) := by
    simp only [radial, map_sum, Finset.sum_mul]
  conv_lhs => rw [← sum_homogeneousComponent f, add, map_sum, sum_inner]
  conv_rhs => rw [← sum_homogeneousComponent f, map_sum, sum_inner, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => homogeneous_inner (hf.part k) hg
    (homogeneousComponent_isHomogeneous k f)

end
end Theory.MatrixOscillator
