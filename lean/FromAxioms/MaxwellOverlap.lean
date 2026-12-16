import FromAxioms.EinsteinChange
import FromAxioms.Maxwell

/-!
# Electromagnetic fields on overlapping charts

The Jacobian need not be constant. Mixed derivatives cancel in dA,
and the inhomogeneous part of the connection cancels derivatives of
both Jacobian factors in ∇F. The contraction is a change of basis
inside a trace. The source here has one lower index.
-/

namespace FromAxioms.CoordinateChange.Overlap
noncomputable section
open Matrix Curvature Maxwell

variable {A B : Type*} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] {n : ℕ}
  {δ : Fin n → Derivation ℝ A A} {D : Fin n → Derivation ℝ B B} (C : Overlap δ D)

def covector (P : Fin n → A) (b : Fin n) := ∑ i, C.J i b * C.pull (P i)

theorem potential_deriv (P : Fin n → A) (a b : Fin n) :
    D a (C.covector P b) =
    ∑ i, D a (C.J i b) * C.pull (P i) +
      ∑ i, ∑ j, C.J i a * C.pull (δ i (P j)) * C.J j b := by
  simp only [covector,map_sum,Derivation.leibniz,smul_eq_mul,C.chain,
    Finset.sum_add_distrib,Finset.mul_sum]
  rw [add_comm,Finset.sum_comm (f := fun i j => C.J i a * C.pull (δ i (P j)) * C.J j b)]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring

theorem field (P : Fin n → A) :
    fieldStrength D (C.covector P) = C.low (fieldStrength δ P) := by
  ext a b
  simp only [fieldStrength_apply,C.potential_deriv,low,Matrix.mul_apply,Matrix.transpose_apply,
    AlgHom.mapMatrix_apply,Matrix.map_apply,map_sub,mul_sub,sub_mul,Finset.sum_mul,
    Finset.sum_sub_distrib]
  simp_rw [C.mixed _ a b]
  rw [add_sub_add_left_eq_sub,Finset.sum_comm (f := fun i j =>
    C.J i a * C.pull (δ i (P j)) * C.J j b)]
  congr 1
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

variable (Γ : Fin n → Mat n A) (F : Mat n A)

theorem along_derivative (c : Fin n) :
    dMat (D c) (C.pull.mapMatrix F) - (C.along Γ c)ᵀ * C.pull.mapMatrix F -
      C.pull.mapMatrix F * C.along Γ c =
    ∑ i, C.J i c • C.pull.mapMatrix (nablaLow δ Γ i F) := by
  rw [C.matrix_chain,along,transpose_sum,Matrix.sum_mul,Matrix.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [nablaLow,map_sub,map_sub,map_mul,map_mul,smul_sub,smul_sub,transpose_smul,
    Matrix.smul_mul,Matrix.mul_smul]
  rfl

theorem derivative (c : Fin n) :
    nablaLow D (C.change Γ) c (C.low F) =
      C.Jᵀ * (∑ i, C.J i c • C.pull.mapMatrix (nablaLow δ Γ i F)) * C.J := by
  rw [nablaLow,low,← C.along_derivative,dMat_mul,dMat_mul,dMat_transpose,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,← transpose_mul,C.intertwine,
    Matrix.mul_assoc _ C.J,C.intertwine,transpose_add,transpose_mul]
  noncomm_ring

theorem raised (q : Mat n A) (c : Fin n) :
    C.high q * nablaLow D (C.change Γ) c (C.low F) =
      C.K * (∑ i, C.J i c • C.pull.mapMatrix (q * nablaLow δ Γ i F)) * C.J := by
  have hi : C.Kᵀ * C.Jᵀ = 1 := by rw [← transpose_mul,show C.J * C.K = 1 from C.inv,transpose_one]
  rw [high,C.derivative,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc _ C.Kᵀ,hi,Matrix.mul_one,Matrix.mul_assoc C.K _ (∑ _, _),
    Matrix.mul_sum]
  simp only [map_mul,Matrix.mul_smul]

theorem source_trace (u : Mat n A) (b : Fin n) :
    current δ Γ u F b = ∑ i, (uᵀ * nablaLow δ Γ i F) i b := by
  simp only [current,divergence,Matrix.mul_apply,transpose_apply]
  rw [Finset.sum_comm]

theorem source (q : Mat n A) :
    current D (C.change Γ) (C.high q) (C.low F) = C.covector (current δ Γ q F) := by
  have ht : (C.high q)ᵀ = C.high qᵀ := by
    rw [high,high,transpose_mul,transpose_mul,transpose_transpose,Matrix.mul_assoc]
    rfl
  funext b
  rw [source_trace,ht]
  simp_rw [C.raised]
  rw [C.contract]
  simp only [covector,source_trace,map_sum,Matrix.mul_apply,Finset.mul_sum,AlgHom.mapMatrix_apply,
    Matrix.map_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [mul_comm, Finset.mul_sum]

end
end FromAxioms.CoordinateChange.Overlap
