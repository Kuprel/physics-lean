import math.MatrixOscillator

/-!
# The filled oscillator levels

The Slater determinant of levels 0 through n−1 is the Vandermonde
polynomial. It is alternating, homogeneous, nonzero and harmonic.
Twice differentiating an occupied orbital either kills it or replaces
it by a multiple of an already occupied orbital.
-/
namespace Theory.MatrixOscillator
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset Matrix

variable {n : ℕ}

def orbitals (n : ℕ) : Matrix (Fin n) (Fin n) (Poly (Fin n)) :=
  vandermonde X

def sea (n : ℕ) : Poly (Fin n) := (orbitals n).det

theorem sea_prod (n : ℕ) : sea n = ∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i) :=
  det_vandermonde _

theorem sea_ne (n : ℕ) : sea n ≠ 0 := by
  intro h
  obtain ⟨_, _, e, d⟩ := (det_vandermonde_eq_zero_iff (v := (X : Fin n → Poly (Fin n)))).mp h
  exact d (X_injective e)

theorem alternating (σ : Equiv.Perm (Fin n)) :
    rename σ (sea n) = Equiv.Perm.sign σ * sea n := by
  rw [sea, AlgHom.map_det, ← Matrix.det_permute]
  congr 1
  ext i j
  simp [orbitals, vandermonde_apply]

def ground (n : ℕ) : ℕ := ∑ i : Fin n, ∑ _j ∈ Ioi i, (1 : ℕ)

theorem ground_value (n : ℕ) : ground n = n * (n-1) / 2 := by
  have e (i : Fin n) : Ioi i = univ.filter (fun j => i < j) := by ext; simp
  have d (j : Fin n) : univ.filter (fun i => i < j) = Iio j := by ext; simp
  simp only [ground, e, sum_filter]
  rw [Finset.sum_comm]
  simp_rw [← sum_filter, d, sum_const, smul_eq_mul, mul_one, Fin.card_Iio]
  rw [Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id]

theorem sea_homogeneous (n : ℕ) : (sea n).IsHomogeneous (ground n) := by
  rw [sea_prod, ground]
  exact IsHomogeneous.prod _ _ _ fun i _ =>
    IsHomogeneous.prod _ _ _ fun j _ => (isHomogeneous_X ℂ j).sub (isHomogeneous_X ℂ i)

theorem sea_shift (c : Poly (Fin n)) :
    aeval (fun i => X i + c) (sea n) = sea n := by
  simp only [sea_prod, map_prod, map_sub, aeval_X, add_sub_add_right_eq_sub]

private def lowered (j : Fin n) (i : Fin n) : Poly (Fin n) :=
  pderiv i (pderiv i (orbitals n i j))

private theorem lower_det (j : Fin n) :
    ((orbitals n).updateCol j (lowered j)).det = 0 := by
  let k : Fin n := ⟨j.val - 2, (Nat.sub_le _ _).trans_lt j.isLt⟩
  let c : Poly (Fin n) := (j.val : Poly (Fin n)) * ↑(j.val - 1)
  have e : lowered j = c • fun i => orbitals n i k := by
    ext1 i
    have z : pderiv i (j.val : Poly (Fin n)) = 0 := by
      rw [← map_natCast (C : ℂ →+* Poly (Fin n)), pderiv_C]
    simp only [lowered, orbitals, vandermonde_apply, pderiv_pow, pderiv_X_self, mul_one,
      pderiv_mul, z, zero_mul, zero_add, Pi.smul_apply, smul_eq_mul, c, k, Nat.sub_sub]
    ring
  rw [e, Matrix.det_updateCol_smul]
  by_cases h : k = j
  · have z : j.val = 0 := by
      have u : j.val - 2 = j.val := congrArg Fin.val h
      omega
    simp [c, z]
  · rw [Matrix.det_updateCol_eq_zero h, mul_zero]

private theorem other_factors (σ : Equiv.Perm (Fin n)) (j : Fin n) (s : Finset (Fin n))
    (h : j ∉ s) : pderiv (σ j) (∏ k ∈ s, orbitals n (σ k) k) = 0 := by
  induction s using Finset.induction_on with
  | empty => exact pderiv_one
  | @insert a s ha ih =>
    rw [mem_insert, not_or] at h
    rw [prod_insert ha, pderiv_mul, ih h.2]
    rw [orbitals, vandermonde_apply, pderiv_pow, pderiv_X_of_ne (σ.injective.ne (Ne.symm h.1)),
      mul_zero, zero_mul, mul_zero, add_zero]

private theorem single_orbital (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    pderiv (σ j) (pderiv (σ j) (∏ k, orbitals n (σ k) k)) =
      ∏ k, (orbitals n).updateCol j (lowered j) (σ k) k := by
  rw [← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase univ
    (fun k => (orbitals n).updateCol j (lowered j) (σ k) k) (mem_univ j),
    updateCol_self, pderiv_mul, other_factors σ j _ (notMem_erase _ _), mul_zero, add_zero,
    pderiv_mul, other_factors σ j _ (notMem_erase _ _), mul_zero, add_zero]
  exact congrArg (lowered j (σ j) * ·) (prod_congr rfl fun k hk =>
    (Matrix.updateCol_ne (mem_erase.mp hk).1).symm)

theorem sea_harmonic (n : ℕ) : lap id (sea n) = 0 := by
  have e (σ : Equiv.Perm (Fin n)) :
      lap id (∏ k, orbitals n (σ k) k) =
        ∑ j, ∏ k, (orbitals n).updateCol j (lowered j) (σ k) k := by
    rw [lap_apply, ← Equiv.sum_comp σ]
    exact sum_congr rfl fun j _ => single_orbital σ j
  calc
    _ = ∑ j : Fin n, ((orbitals n).updateCol j (lowered j)).det := by
      simp only [sea, det_apply, map_sum, Units.smul_def, map_zsmul, e, Finset.smul_sum]
      rw [Finset.sum_comm]
    _ = 0 := by simp [lower_det]

end
end Theory.MatrixOscillator
