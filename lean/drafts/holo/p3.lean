import Mathlib
import FromAxioms.Raychaudhuri
import FromAxioms.Curvature
import FromAxioms.Scales

namespace FromAxioms.Holography

open Set MeasureTheory Filter Topology Real Matrix
open FromAxioms.Raychaudhuri

variable {m : ℕ}

/-- The transpose passes through the derivative. -/
theorem hasDerivAt_transpose {M : ℝ → Matrix (Fin m) (Fin m) ℝ} {M' : Matrix (Fin m) (Fin m) ℝ}
    {t : ℝ} (h : HasDerivAt M M' t) : HasDerivAt (fun s => (M s)ᵀ) M'ᵀ t :=
  (hasDerivAt_matrix_iff _ _ _).mpr fun i j => (hasDerivAt_matrix_iff _ _ _).mp h j i

/-- The derivative of a difference of matrices. -/
theorem hasDerivAt_sub {A B : ℝ → Matrix (Fin m) (Fin m) ℝ} {A' B' : Matrix (Fin m) (Fin m) ℝ}
    {t : ℝ} (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s => A s - B s) (A' - B') t :=
  (hasDerivAt_matrix_iff _ _ _).mpr fun i j =>
    ((hasDerivAt_matrix_iff _ _ _).mp hA i j).sub ((hasDerivAt_matrix_iff _ _ _).mp hB i j)

/-- The quantity `Jᵀ J' - J'ᵀ J` does not change along the ray when the tidal matrix is
symmetric. -/
theorem wronskian_hasDerivAt (J J' K : ℝ → Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (h : Deviation J J' K t) (hK : (K t).IsSymm) :
    HasDerivAt (fun s => (J s)ᵀ * J' s - (J' s)ᵀ * J s) 0 t := by
  have h1 := hasDerivAt_mul (hasDerivAt_transpose h.velocity) h.law
  have h2 := hasDerivAt_mul (hasDerivAt_transpose h.law) h.velocity
  have h3 := hasDerivAt_sub h1 h2
  have e : (J' t)ᵀ * J' t + (J t)ᵀ * -(K t * J t) - ((-(K t * J t))ᵀ * J t + (J' t)ᵀ * J' t)
      = 0 := by
    rw [Matrix.transpose_neg, Matrix.transpose_mul, hK.eq]
    noncomm_ring
  rw [e] at h3
  exact h3

/-- A bundle has no twist exactly when `Jᵀ J' = J'ᵀ J`. -/
theorem deformation_isSymm_iff (J J' : ℝ → Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (hdet : (J t).det ≠ 0) :
    (deformation J J' t).IsSymm ↔ (J t)ᵀ * J' t - (J' t)ᵀ * J t = 0 := by
  have hunit : IsUnit (J t).det := IsUnit.mk0 _ hdet
  have hr : J t * (J t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
  have hl : (J t)⁻¹ * J t = 1 := Matrix.nonsing_inv_mul _ hunit
  have hrT : ((J t)⁻¹)ᵀ * (J t)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hr, Matrix.transpose_one]
  have hlT : (J t)ᵀ * ((J t)⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hl, Matrix.transpose_one]
  unfold Matrix.IsSymm deformation
  rw [Matrix.transpose_mul, sub_eq_zero]
  constructor
  · intro h
    calc (J t)ᵀ * J' t = (J t)ᵀ * (J' t * (J t)⁻¹) * J t := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hl, Matrix.mul_one]
      _ = (J t)ᵀ * (((J t)⁻¹)ᵀ * (J' t)ᵀ) * J t := by rw [h]
      _ = (J' t)ᵀ * J t := by
          rw [← Matrix.mul_assoc, hlT, Matrix.one_mul]
  · intro h
    calc ((J t)⁻¹)ᵀ * (J' t)ᵀ = ((J t)⁻¹)ᵀ * ((J' t)ᵀ * J t) * (J t)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hr, Matrix.mul_one]
      _ = ((J t)⁻¹)ᵀ * ((J t)ᵀ * J' t) * (J t)⁻¹ := by rw [h]
      _ = J' t * (J t)⁻¹ := by
          rw [← Matrix.mul_assoc, hrT, Matrix.one_mul]

/-- No twist at the start means no twist later. -/
theorem twist_free_stays_twist_free (J J' K : ℝ → Matrix (Fin m) (Fin m) ℝ) (L : ℝ)
    (hdev : ∀ x ∈ Icc 0 L, Deviation J J' K x)
    (hdet : ∀ x ∈ Icc 0 L, (J x).det ≠ 0)
    (hK : ∀ x ∈ Icc 0 L, (K x).IsSymm)
    (h0 : (deformation J J' 0).IsSymm) :
    ∀ x ∈ Icc 0 L, (deformation J J' x).IsSymm := by
  intro x hx
  have hx0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_refl 0, hx.1.trans hx.2⟩
  have hW : ∀ y ∈ Icc 0 L, HasDerivAt (fun s => (J s)ᵀ * J' s - (J' s)ᵀ * J s) 0 y :=
    fun y hy => wronskian_hasDerivAt J J' K y (hdev y hy) (hK y hy)
  rw [deformation_isSymm_iff J J' x (hdet x hx)]
  have hW0 := (deformation_isSymm_iff J J' 0 (hdet 0 hx0)).mp h0
  ext i j
  have hentry : ∀ y ∈ Icc 0 L,
      HasDerivAt (fun s => ((J s)ᵀ * J' s - (J' s)ᵀ * J s) i j) 0 y := by
    intro y hy
    have := (hasDerivAt_matrix_iff _ _ _).mp (hW y hy) i j
    simpa using this
  have hconst := constant_of_has_deriv_right_zero
    (f := fun s => ((J s)ᵀ * J' s - (J' s)ᵀ * J s) i j) (a := 0) (b := L)
    (fun y hy => (hentry y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hentry y (Ico_subset_Icc_self hy)).hasDerivWithinAt) x hx
  rw [hconst]
  exact congrFun (congrFun hW0 i) j

/-! ## An example -/

theorem model_deformation (ρ s : ℝ) :
    deformation (modelJ ρ) (modelJ' ρ) s = (-ρ * s / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have he : Real.exp (-ρ * s ^ 2 / 4) ≠ 0 := Real.exp_ne_zero _
  unfold deformation
  rw [model_inv]
  simp only [modelJ', Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
  congr 1
  field_simp

theorem model_det_pos (ρ s : ℝ) : 0 < (modelJ ρ s).det := by
  simp only [modelJ, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  positivity

theorem model_tidal_trace (ρ s : ℝ) : (modelK ρ s).trace = ρ - ρ ^ 2 * s ^ 2 / 2 := by
  simp only [modelK, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  push_cast
  ring

theorem model_tidal_symm (ρ s : ℝ) : (modelK ρ s).IsSymm := by
  unfold modelK Matrix.IsSymm
  rw [Matrix.transpose_smul, Matrix.transpose_one]

theorem bound_assumptions_can_hold (ρ l2 L : ℝ) (hρ : 0 < ρ) (hl : 0 < l2) (hρL : ρ * L ^ 2 ≤ 1) :
    (∀ x ∈ Icc 0 L, Deviation (modelJ ρ) (modelJ' ρ) (modelK ρ) x) ∧
    (∀ x ∈ Icc 0 L, 0 < (modelJ ρ x).det) ∧
    (∀ x ∈ Icc 0 L, (modelK ρ x).IsSymm) ∧
    (deformation (modelJ ρ) (modelJ' ρ) 0).IsSymm ∧
    ContinuousOn (fun x : ℝ => ρ * x / (8 * l2)) (Icc 0 L) ∧
    (∀ x ∈ Ioo 0 L, HasDerivAt (fun x : ℝ => ρ * x / (8 * l2)) (ρ / (8 * l2)) x) ∧
    (∀ x ∈ Ioo 0 L, ρ / (8 * l2) ≤ (modelK ρ x).trace / (4 * l2)) ∧
    ρ * 0 / (8 * l2) ≤ -expansion (modelJ ρ) (modelJ' ρ) 0 / (4 * l2) ∧
    (∀ x, 0 < x → 0 < ρ * x / (8 * l2)) ∧ (modelK ρ 0).trace ≠ 0 := by
  refine ⟨fun x _ => model_deviation ρ x, fun x _ => model_det_pos ρ x,
    fun x _ => model_tidal_symm ρ x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [model_deformation]
    unfold Matrix.IsSymm
    rw [Matrix.transpose_smul, Matrix.transpose_one]
  · exact (continuous_const.mul continuous_id).div_const _ |>.continuousOn
  · intro x _
    have h := ((hasDerivAt_id' x).const_mul ρ).div_const (8 * l2)
    simpa using h
  · intro x hx
    rw [model_tidal_trace]
    have hx2 : x ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hx.1.le hx.2.le 2
    have h1 : ρ * x ^ 2 ≤ 1 := (mul_le_mul_of_nonneg_left hx2 hρ.le).trans hρL
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hρ.le (sub_nonneg.mpr h1)]
  · rw [model_expansion]
    simp
  · intro x hx
    positivity
  · rw [model_tidal]
    exact hρ.ne'

end FromAxioms.Holography
