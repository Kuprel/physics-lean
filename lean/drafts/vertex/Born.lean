import Mathlib

/-!
# Born series for a resolvent

The right-handed Lippmann-Schwinger equation in a ring, its finite Born expansion, and the
Neumann series in a complete normed ring. Square matrices with the Frobenius norm are the
finite-dimensional case.

`MvPolynomial` Fock space is not given a complete norm here, and a creation operator is not
bounded here. `resolvent_series` is not applied to that space, and it is not a `tree-rules`
claim. The `λ g` coefficient is pure algebra on a `ℂ`-algebra.
-/

noncomputable section

open Matrix Finset
open scoped Ring

namespace FromAxioms.Born

variable {A : Type*}

/-- Right-handed Lippmann-Schwinger: one right inverse for `z - H0` and one left inverse for
`z - (H0 + V)` give `G = G0 + G0 V G`. -/
theorem lippmann_schwinger [Ring A] {G0 G H0 V z : A}
    (h0 : G0 * (z - H0) = 1) (h : (z - (H0 + V)) * G = 1) :
    G = G0 + G0 * V * G := by
  have hfull : (z - H0 - V) * G = 1 := by
    simpa [sub_add_eq_sub_sub] using h
  have hstep : (z - H0) * G = 1 + V * G := by
    have hsub : (z - H0) * G - V * G = 1 := by
      simpa [sub_mul] using hfull
    calc
      (z - H0) * G = (z - H0) * G - V * G + V * G := by rw [sub_add_cancel]
      _ = 1 + V * G := by rw [hsub]
  calc
    G = (G0 * (z - H0)) * G := by rw [h0, one_mul]
    _ = G0 * ((z - H0) * G) := by rw [mul_assoc]
    _ = G0 * (1 + V * G) := by rw [hstep]
    _ = G0 * 1 + G0 * (V * G) := by rw [mul_add]
    _ = G0 + G0 * V * G := by rw [mul_one, mul_assoc]

/-- The same identity with the full resolvent on the left, from `Ring.inverse_sub_inverse`. -/
theorem lippmann_schwinger_left [Ring A] {H0 V z : A}
    (h0 : IsUnit (z - H0)) (hV : IsUnit (z - (H0 + V))) :
    Ring.inverse (z - (H0 + V)) - Ring.inverse (z - H0) =
      Ring.inverse (z - (H0 + V)) * V * Ring.inverse (z - H0) := by
  have hdiff : (z - H0) - (z - (H0 + V)) = V := by noncomm_ring
  rw [Ring.inverse_sub_inverse (iff_of_true hV h0), hdiff]

/-- Right-handed form of `spectrum.resolvent_sub_resolvent`. -/
theorem lippmann_schwinger_resolvent [Ring A] [Algebra ℂ A] {H0 V : A} {z : ℂ}
    (h0 : z ∈ resolventSet ℂ H0) (hV : z ∈ resolventSet ℂ (H0 + V)) :
    resolvent (H0 + V) z =
      resolvent H0 z + resolvent H0 z * V * resolvent (H0 + V) z := by
  have hneg : H0 - (H0 + V) = -V := by noncomm_ring
  calc
    resolvent (H0 + V) z =
        resolvent H0 z - (resolvent H0 z - resolvent (H0 + V) z) := by
      exact (sub_sub_self _ _).symm
    _ = resolvent H0 z -
          resolvent H0 z * (H0 - (H0 + V)) * resolvent (H0 + V) z := by
      rw [spectrum.resolvent_sub_resolvent h0 hV]
    _ = resolvent H0 z - resolvent H0 z * (-V) * resolvent (H0 + V) z := by
      rw [hneg]
    _ = resolvent H0 z + resolvent H0 z * V * resolvent (H0 + V) z := by
      noncomm_ring

/-- The one-sided hypotheses hold for a nonzero interaction on `ℂ`. -/
theorem lippmann_schwinger_hypotheses_hold :
    ∃ G0 G H0 V z : ℂ,
      G0 * (z - H0) = 1 ∧ (z - (H0 + V)) * G = 1 ∧ V ≠ 0 := by
  refine ⟨2⁻¹, 1, 0, 1, 2, ?_, ?_, one_ne_zero⟩
  · ring
  · ring

/-- The resolvent-set hypotheses hold for the same data. -/
theorem lippmann_schwinger_resolvent_hypotheses_hold :
    ∃ (H0 V : ℂ) (z : ℂ),
      z ∈ resolventSet ℂ H0 ∧ z ∈ resolventSet ℂ (H0 + V) ∧ V ≠ 0 := by
  refine ⟨0, 1, 2, ?_, ?_, one_ne_zero⟩
  · rw [spectrum.mem_resolventSet_iff]
    simp [isUnit_iff_ne_zero, Algebra.algebraMap_self, RingHom.id_apply]
  · rw [spectrum.mem_resolventSet_iff]
    simp [isUnit_iff_ne_zero, Algebra.algebraMap_self, RingHom.id_apply]
    norm_num

/-- Finite expansion: `n` Born terms plus the exact remainder `(G0 V)^n G`. -/
theorem born_finite [Ring A] {G0 G V : A} (h : G = G0 + G0 * V * G) (n : ℕ) :
    G = (∑ k ∈ range n, (G0 * V) ^ k * G0) + (G0 * V) ^ n * G := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit :
        (G0 * V) ^ n * G0 + (G0 * V) ^ (n + 1) * G =
          (G0 * V) ^ n * (G0 + G0 * V * G) := by
      rw [pow_succ, mul_assoc, ← mul_add]
    calc
      G = (∑ k ∈ range n, (G0 * V) ^ k * G0) + (G0 * V) ^ n * G := by
        rw [← ih]
      _ = (∑ k ∈ range n, (G0 * V) ^ k * G0) +
            (G0 * V) ^ n * (G0 + G0 * V * G) := by
        apply congrArg (fun t =>
          (∑ k ∈ range n, (G0 * V) ^ k * G0) + (G0 * V) ^ n * t) h
      _ = (∑ k ∈ range n, (G0 * V) ^ k * G0) +
            ((G0 * V) ^ n * G0 + (G0 * V) ^ (n + 1) * G) := by
        rw [← hsplit]
      _ = (∑ k ∈ range (n + 1), (G0 * V) ^ k * G0) + (G0 * V) ^ (n + 1) * G := by
        rw [← add_assoc, ← sum_range_succ]

/-- Two Born steps, with the products written out. -/
theorem born_two [Ring A] {G0 G V : A} (h : G = G0 + G0 * V * G) :
    G = G0 + G0 * V * G0 + G0 * V * G0 * V * G := by
  have h2 := born_finite h 2
  rw [sum_range_succ, sum_range_succ, sum_range_zero, zero_add, pow_zero, one_mul,
    pow_one] at h2
  refine h2.trans ?_
  rw [pow_two]
  simp only [mul_assoc]

/-- A nilpotent step on `Fin 2`, `!![0, 1; 0, 0]`. -/
def stepV : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

theorem stepV_mul_self : stepV * stepV = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stepV, mul_apply, Fin.sum_univ_two]

/-- `born_two` is realized by that nilpotent step, and `G0 V G0` is not zero. -/
theorem born_two_matrix_witness :
    ∃ G0 G V : Matrix (Fin 2) (Fin 2) ℂ,
      V * V = 0 ∧ G = G0 + G0 * V * G ∧ G0 * V * G0 ≠ 0 := by
  refine ⟨1, 1 + stepV, stepV, stepV_mul_self, ?_, ?_⟩
  · have hmul : (1 : Matrix (Fin 2) (Fin 2) ℂ) * stepV * (1 + stepV) = stepV := by
      rw [one_mul, mul_add, mul_one, stepV_mul_self, add_zero]
    rw [hmul]
  · intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [stepV, one_mul, mul_one] at h01

section Series

variable [NormedRing A] [CompleteSpace A]

/-- `inverse (inverse G0 - V) = G0 * inverse (1 - V G0)` when `‖V G0‖ < 1`. -/
theorem resolvent_as_geometric {G0 V : A} (hG0 : IsUnit G0) (hV : ‖V * G0‖ < 1) :
    Ring.inverse (Ring.inverse G0 - V) = G0 * Ring.inverse (1 - V * G0) := by
  have hone : IsUnit (1 - V * G0) := isUnit_one_sub_of_norm_lt_one hV
  have hprod : (1 - V * G0) * Ring.inverse G0 = Ring.inverse G0 - V := by
    calc
      (1 - V * G0) * Ring.inverse G0 =
          Ring.inverse G0 - (V * G0) * Ring.inverse G0 := by noncomm_ring
      _ = Ring.inverse G0 - V * (G0 * Ring.inverse G0) := by rw [mul_assoc]
      _ = Ring.inverse G0 - V := by
        rw [Ring.mul_inverse_cancel G0 hG0, mul_one]
  rw [← hprod, Ring.inverse_mul (Or.inl hone), Ring.inverse_inverse hG0]

/-- Neumann series. Needs `‖V G0‖ < 1` in a complete normed ring, so not for Fock. -/
theorem resolvent_series {G0 V : A} (hG0 : IsUnit G0) (hV : ‖V * G0‖ < 1) :
    Ring.inverse (Ring.inverse G0 - V) = ∑' n, G0 * (V * G0) ^ n := by
  rw [resolvent_as_geometric hG0 hV, ← geom_series_eq_inverse (V * G0) hV]
  exact (Summable.tsum_mul_left G0 (summable_geometric_of_norm_lt_one hV)).symm

/-- The same series cut after `n` terms, with the geometric remainder. -/
theorem resolvent_truncation {G0 V : A} (hG0 : IsUnit G0) (hV : ‖V * G0‖ < 1)
    (n : ℕ) :
    Ring.inverse (Ring.inverse G0 - V) =
      (∑ k ∈ range n, G0 * (V * G0) ^ k) +
        G0 * (V * G0) ^ n * Ring.inverse (1 - V * G0) := by
  rw [resolvent_as_geometric hG0 hV]
  nth_rw 1 [NormedRing.inverse_one_sub_nth_order' n hV]
  rw [mul_add, mul_sum]
  simp only [mul_assoc]

/-- A nonzero contraction on `ℂ`: `G0 = 1`, `V = 1/2`. -/
theorem resolvent_series_hypotheses_hold :
    ∃ G0 V : ℂ, IsUnit G0 ∧ ‖V * G0‖ < 1 ∧ V ≠ 0 := by
  refine ⟨1, 2⁻¹, isUnit_one, ?_, inv_ne_zero two_ne_zero⟩
  simp only [mul_one, norm_inv, RCLike.norm_ofNat]
  norm_num

end Series

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One intermediate sum over a diagonal free resolvent. -/
theorem second_order_element (E : ι → ℂ) (V : Matrix ι ι ℂ) (z : ℂ) (f i : ι) :
    (V * diagonal (fun n => (z - E n)⁻¹) * V) f i =
      ∑ n, V f n * V n i / (z - E n) := by
  rw [mul_apply]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_apply, sum_eq_single n]
  · rw [diagonal_apply_eq, div_eq_mul_inv]
    ring
  · intro k _ hk
    have hd : diagonal (fun t => (z - E t)⁻¹) k n = 0 :=
      diagonal_apply_ne (fun t => (z - E t)⁻¹) hk
    rw [hd, mul_zero]
  · intro hn
    exact (hn (mem_univ n)).elim

/-- The diagonal matrix element is not identically zero. -/
theorem second_order_element_ne_zero :
    ∃ (E : Fin 2 → ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) (f i : Fin 2),
      (V * diagonal (fun n => (z - E n)⁻¹) * V) f i ≠ 0 := by
  refine ⟨fun _ => 0, 1, 1, 0, 0, ?_⟩
  rw [second_order_element]
  simp [one_apply]

private theorem mul_square [Ring A] (G a b : A) :
    (a + b) * G * (a + b) =
      a * G * a + a * G * b + (b * G * a + b * G * b) := by
  noncomm_ring

private theorem add_group4 {α : Type*} [AddCommMonoid α] (x y z w : α) :
    (x + y) + (z + w) = x + (y + z) + w := by
  abel

variable [Ring A] [Algebra ℂ A]

private theorem scale_mul_scale (a b : ℂ) (X G Y : A) :
    (a • X) * G * (b • Y) = (a * b) • (X * G * Y) := by
  calc
    (a • X) * G * (b • Y) = (a • (X * G)) * (b • Y) := by rw [smul_mul_assoc]
    _ = a • ((X * G) * (b • Y)) := by rw [smul_mul_assoc]
    _ = a • (b • ((X * G) * Y)) := by rw [mul_smul_comm]
    _ = (a * b) • ((X * G) * Y) := by rw [smul_smul]
    _ = (a * b) • (X * G * Y) := by rw [mul_assoc]

private theorem quad_expand (lam g : ℂ) (G Vh Ve : A) :
    (lam • Vh + g • Ve) * G * (lam • Vh + g • Ve) =
      (lam * lam) • (Vh * G * Vh) +
        (lam * g) • (Vh * G * Ve + Ve * G * Vh) +
        (g * g) • (Ve * G * Ve) := by
  calc
    (lam • Vh + g • Ve) * G * (lam • Vh + g • Ve) =
        (lam • Vh) * G * (lam • Vh) + (lam • Vh) * G * (g • Ve) +
          ((g • Ve) * G * (lam • Vh) + (g • Ve) * G * (g • Ve)) := by
      rw [mul_square]
    _ = (lam * lam) • (Vh * G * Vh) + (lam * g) • (Vh * G * Ve) +
          ((g * lam) • (Ve * G * Vh) + (g * g) • (Ve * G * Ve)) := by
      rw [scale_mul_scale, scale_mul_scale, scale_mul_scale, scale_mul_scale]
    _ = (lam * lam) • (Vh * G * Vh) + (lam * g) • (Vh * G * Ve) +
          ((lam * g) • (Ve * G * Vh) + (g * g) • (Ve * G * Ve)) := by
      rw [mul_comm g lam]
    _ = (lam * lam) • (Vh * G * Vh) +
          ((lam * g) • (Vh * G * Ve) + (lam * g) • (Ve * G * Vh)) +
          (g * g) • (Ve * G * Ve) := by
      rw [add_group4]
    _ = (lam * lam) • (Vh * G * Vh) +
          (lam * g) • (Vh * G * Ve + Ve * G * Vh) +
          (g * g) • (Ve * G * Ve) := by
      rw [← smul_add]

/-- `F 1 1 - F 1 0 - F 0 1 + F 0 0`, the coefficient of `lam * g`. -/
def lambdaGCoeff (F : ℂ → ℂ → ℂ) : ℂ :=
  F 1 1 - F 1 0 - F 0 1 + F 0 0

/-- Cross term of `Vh + Ve` inside one quadratic `X G X`. -/
theorem lambda_g_cross (G Vh Ve : A) (bracket : A →ₗ[ℂ] ℂ) :
    bracket ((Vh + Ve) * G * (Vh + Ve)) - bracket (Vh * G * Vh) -
        bracket (Ve * G * Ve) =
      bracket (Vh * G * Ve) + bracket (Ve * G * Vh) := by
  rw [mul_square]
  simp only [map_add]
  ring

private theorem coeff_shape (G Vh Ve : A) (bracket : A →ₗ[ℂ] ℂ) (lam g : ℂ) :
    bracket (lam • Vh + g • Ve +
        (lam • Vh + g • Ve) * G * (lam • Vh + g • Ve)) =
      lam * bracket Vh + g * bracket Ve + (lam * lam) * bracket (Vh * G * Vh) +
        (lam * g) * bracket (Vh * G * Ve + Ve * G * Vh) +
        (g * g) * bracket (Ve * G * Ve) := by
  rw [quad_expand]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

/-- The same cross term, read off as the `lam * g` coefficient of `⟨V + V G V⟩`. -/
theorem lambda_g_coeff (G Vh Ve : A) (bracket : A →ₗ[ℂ] ℂ) :
    lambdaGCoeff (fun lam g =>
        bracket (lam • Vh + g • Ve +
          (lam • Vh + g • Ve) * G * (lam • Vh + g • Ve))) =
      bracket (Vh * G * Ve + Ve * G * Vh) := by
  unfold lambdaGCoeff
  simp only [coeff_shape]
  ring

/-- The cross term is not identically zero. -/
theorem lambda_g_coeff_ne_zero :
    ∃ (G Vh Ve : ℂ) (bracket : ℂ →ₗ[ℂ] ℂ),
      lambdaGCoeff (fun lam g =>
          bracket (lam • Vh + g • Ve +
            (lam • Vh + g • Ve) * G * (lam • Vh + g • Ve))) ≠
        0 := by
  refine ⟨1, 1, 1, LinearMap.id, ?_⟩
  rw [lambda_g_coeff]
  norm_num

section Frobenius

open scoped Matrix.Norms.Frobenius

/-- Neumann series for square matrices in the Frobenius norm, which is complete. -/
theorem resolvent_series_matrix {n : ℕ} {G0 V : Matrix (Fin n) (Fin n) ℂ}
    (hG0 : IsUnit G0) (hV : ‖V * G0‖ < 1) :
    Ring.inverse (Ring.inverse G0 - V) = ∑' k, G0 * (V * G0) ^ k := by
  have : ProperSpace (Matrix (Fin n) (Fin n) ℂ) :=
    FiniteDimensional.proper ℂ (Matrix (Fin n) (Fin n) ℂ)
  exact resolvent_series hG0 hV

/-- One corner entry `1/2`. Its Frobenius norm is `1/2`. -/
def halfCorner : Matrix (Fin 2) (Fin 2) ℂ :=
  of fun i j => if i = 0 ∧ j = 0 then 2⁻¹ else 0

theorem halfCorner_norm : ‖halfCorner‖ = (2 : ℝ)⁻¹ := by
  have hne : (1 : Fin 2) ≠ 0 := by decide
  have h00 : halfCorner 0 0 = 2⁻¹ := by
    simp [halfCorner, of_apply]
  have h01 : halfCorner 0 1 = 0 := by
    simp [halfCorner, of_apply, hne]
  have h10 : halfCorner 1 0 = 0 := by
    simp [halfCorner, of_apply, hne]
  have h11 : halfCorner 1 1 = 0 := by
    simp [halfCorner, of_apply, hne]
  have hz : ‖(0 : ℂ)‖ ^ (2 : ℝ) = 0 := by
    rw [norm_zero, Real.zero_rpow (by norm_num)]
  have hn : ‖(2⁻¹ : ℂ)‖ ^ (2 : ℝ) = (4 : ℝ)⁻¹ := by
    rw [norm_inv, RCLike.norm_ofNat]
    norm_num
  rw [frobenius_norm_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    h00, h01, h10, h11, hz, hn, add_zero, zero_add, ← Real.sqrt_eq_rpow]
  rw [show (4 : ℝ)⁻¹ = (2 : ℝ)⁻¹ ^ 2 by norm_num, add_zero]
  exact Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)

/-- Frobenius hypotheses: a unit free resolvent and a nonzero `‖V‖ < 1`. -/
theorem resolvent_series_matrix_hypotheses_hold :
    ∃ G0 V : Matrix (Fin 2) (Fin 2) ℂ,
      IsUnit G0 ∧ ‖V * G0‖ < 1 ∧ V ≠ 0 := by
  refine ⟨1, halfCorner, isUnit_one, ?_, ?_⟩
  · rw [mul_one, halfCorner_norm]
    norm_num
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [halfCorner, of_apply] at h00

end Frobenius

end FromAxioms.Born
