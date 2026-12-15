import FromAxioms.RiemannChange

/-!
# Ricci, scalar and Einstein curvature in the two coordinate systems

The upper slot and the first differentiation slot contract by invariance
of the trace. This also proves covariance for nonsymmetric Ricci tensors.
-/

namespace FromAxioms.CoordinateChange.Overlap
noncomputable section
open Matrix Curvature

variable {A B : Type*} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] {n : ℕ}
    {δ : Fin n → Derivation ℝ A A} {D : Fin n → Derivation ℝ B B}
    (C : Overlap δ D)

theorem trace_cancel (W : Mat n B) : (C.K * W * C.J).trace = W.trace := by
  rw [trace_mul_cycle, show C.J * C.K = 1 from C.inv, one_mul]

theorem contract (V : Fin n → Mat n B) (b : Fin n) :
    (∑ c, (C.K * (∑ i, C.J i c • V i) * C.J) c b) = ∑ i, (V i * C.J) i b := by
  let W : Mat n B := fun p i => (V i * C.J) p b
  change _ = W.trace
  rw [← C.trace_cancel W, trace]
  apply Finset.sum_congr rfl
  intro c _
  rw [diag_apply, mul_assoc, mul_assoc C.K W, Matrix.mul_apply]
  conv_rhs => rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.sum_mul, Matrix.sum_apply]
  conv_rhs => rw [Matrix.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_comm]

variable (Γ : Fin n → Mat n A)

theorem ricci_change :
    ricci D (C.change Γ) = C.low (ricci δ Γ) := by
  ext b d
  let V (i : Fin n) := ∑ j, C.J j d • C.pull.mapMatrix (curvature δ Γ i j)
  have e (c : Fin n) :
      C.directions (curvature δ Γ) c d = ∑ i, C.J i c • V i := by
    simp only [directions, V, Finset.smul_sum, smul_smul]
  change (∑ c, curvature D (C.change Γ) c d c b) = _
  simp_rw [C.riemann, e]
  rw [C.contract V, low]
  simp only [V, Matrix.sum_mul, Matrix.sum_apply, Matrix.smul_mul, Matrix.smul_apply,
    smul_eq_mul]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, AlgHom.mapMatrix_apply,
    Matrix.map_apply, ricci, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring

private theorem scalar_trace {R : Type*} [CommRing R] [Algebra ℝ R]
    (d : Fin n → Derivation ℝ R R) (G : Fin n → Mat n R) (h : Mat n R) :
    scalar d G h = (hᵀ * ricci d G).trace := by
  simp only [Curvature.scalar, trace, diag_apply, Matrix.mul_apply, transpose_apply]
  rw [Finset.sum_comm]

theorem scalar_change (h : Mat n A) :
    scalar D (C.change Γ) (C.high h) = C.pull (scalar δ Γ h) := by
  have i : C.Kᵀ * C.Jᵀ = 1 := by rw [← transpose_mul, show C.J * C.K = 1 from C.inv, transpose_one]
  rw [scalar_trace, C.ricci_change, high, low, transpose_mul, transpose_mul,
    transpose_transpose, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ C.Kᵀ,
    i, mul_one, mul_assoc C.K, C.trace_cancel, scalar_trace]
  change (C.pull.mapMatrix hᵀ * C.pull.mapMatrix (ricci δ Γ)).trace = _
  rw [← map_mul]
  simp only [trace, diag_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, map_sum]

theorem einstein_change (g h : Mat n A) :
    einstein D (C.change Γ) (C.low g) (C.high h) = C.low (einstein δ Γ g h) := by
  have scale (s : A) : C.pull.mapMatrix (s • g) = C.pull s • C.pull.mapMatrix g := by
    ext a b
    exact map_mul C.pull s (g a b)
  rw [einstein, C.ricci_change, C.scalar_change, einstein, low, low, low, map_sub, scale,
    map_smul, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem metric_einstein {g h : Mat n A} (hg : gᵀ = g) (hi : g * h = 1) :
    einstein D (leviCivita D (C.low g) (C.high h)) (C.low g) (C.high h) =
      C.low (einstein δ (leviCivita δ g h) g h) := by
  rw [C.connection hg hi, C.einstein_change]

/-- Conservation in the new chart, expressed using the old Einstein tensor. -/
theorem conserved {g h : Mat n A} (hg : gᵀ = g) (hi : g * h = 1) (d : Fin n) :
    divergence D (leviCivita D (C.low g) (C.high h)) (C.high h)
      (C.low (einstein δ (leviCivita δ g h) g h)) d = 0 := by
  rw [← C.metric_einstein hg hi]
  exact einstein_tensor_of_metric_conserved D _ _ C.commute (C.symmetric hg) (C.inverse hi) d

end
end FromAxioms.CoordinateChange.Overlap
