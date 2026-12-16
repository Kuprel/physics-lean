import FromAxioms.ReplicaAverages

/-! # Uniqueness of the replica continuation for positive spectral moments

Use the probability measure on eigenvalues obtained by weighting each
eigenvalue by itself. The trace at replica number n is its (n-1)-st
moment. Continuum probability measures are allowed too.
-/
namespace FromAxioms.ReplicaAverages
open MeasureTheory Real Set
noncomputable section
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {A q : ℝ}

theorem integrable (supp : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) (hq : 0 ≤ q) :
    Integrable (fun x : ℝ => x^q) μ := by
  apply Integrable.of_bound (Real.continuous_rpow_const hq).aestronglyMeasurable 1
  filter_upwards [supp] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.1 q)]
  exact Real.rpow_le_one hx.1 hx.2 hq

theorem continuation (ha : 0 ≤ A) (supp : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1)
    (integer : ∀ n : ℕ, (∫ x, x^n ∂μ) = moment A n) (hq : 0 ≤ q) :
    (∫ x, x^q ∂μ) = moment A q := by
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro δ hd
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 (fun x => x^q)
    (Real.continuous_rpow_const hq).continuousOn (δ/2) (by positivity)
  have hi (i : ℕ) : Integrable (fun x => p.coeff i * x^i) μ := by
    simpa only [Real.rpow_natCast] using
      (integrable supp (Nat.cast_nonneg i)).const_mul (p.coeff i)
  have he : (∫ x, p.eval x ∂μ) = value p A := by
    simp_rw [Polynomial.eval_eq_sum_range]
    rw [integral_finsetSum _ (fun i _ => hi i)]
    simp only [integral_const_mul,integer,value]
  have hi' : Integrable (fun x => p.eval x) μ := by
    simp_rw [Polynomial.eval_eq_sum_range]
    exact integrable_finsetSum _ (fun i _ => hi i)
  have h := norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun x => p.eval x - x^q)
    (C:=δ/2) (supp.mono fun x hx => by rw [Real.norm_eq_abs]; exact (hp x hx).le)
  rw [integral_sub hi' (integrable supp hq),he,Real.norm_eq_abs,abs_sub_comm] at h
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,mul_one] at h
  exact (abs_sub_le _ (value p A) _).trans ((add_le_add h (approx ha hq p hp)).trans
    (by linarith))
end
end FromAxioms.ReplicaAverages
