import math.EventSnapshot

/-!
# Openness of the commutator test

Failure is witnessed by a skew matrix of norm one commuting with
the measured block. The space of such witnesses is compact.
-/
namespace Theory.JacobiEvolution.Coupled.Full
noncomputable section
open Matrix Filter Set Topology
open scoped Matrix.Norms.Operator

variable {m : ℕ} {M : Screen m}

theorem Rigid.scale (h : Rigid M) {c : ℝ} (hc : c ≠ 0) : Rigid (c • M) := by
  intro Z s k
  rw [Matrix.smul_mul,Matrix.mul_smul] at k
  exact h Z s (smul_right_injective _ hc k)

theorem Rigid.of_affine {c d : ℝ} (h : Rigid (c • (M - d • (1 : Screen m)))) :
    Rigid M := by
  intro Z s k
  apply h Z s
  rw [Matrix.smul_mul,Matrix.mul_smul,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    one_mul,mul_one,k]

theorem Rigid.rotate (h : Rigid M) (Q : Screen m) (o : Q*Qᵀ = 1) :
    Rigid (Qᵀ*M*Q) := by
  intro Z s k
  have l := mul_eq_one_comm.mp o
  have e : Q * Z * Qᵀ = 0 := by
    apply h
    · rw [transpose_mul,transpose_mul,transpose_transpose,s,neg_mul,mul_neg,Matrix.mul_assoc]
    · have r := congrArg (fun T => Q * T * Qᵀ) k
      have a (A : Screen m) : Q*(Qᵀ*A) = A := by rw [← Matrix.mul_assoc,o,one_mul]
      simp only [Matrix.mul_assoc,a,o,mul_one] at r
      simpa only [Matrix.mul_assoc] using r
  have t := congrArg (fun T => Qᵀ * T * Q) e
  simp only [Matrix.mul_assoc,l,mul_one,mul_zero,zero_mul] at t
  simpa only [← Matrix.mul_assoc,l,one_mul] using t

theorem rigid_open : IsOpen {M : Screen m | Rigid M} := by
  let S := Metric.sphere (0 : Screen m) 1
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let R : Set (Screen m × S) := {p | (p.2.val)ᵀ = -p.2.val ∧ p.1*p.2.val = p.2.val*p.1}
  have r : IsClosed R :=
    (isClosed_eq (by fun_prop : Continuous fun p : Screen m × S => (p.2.val)ᵀ)
      (by fun_prop : Continuous fun p : Screen m × S => -p.2.val)).inter
      (isClosed_eq (by fun_prop : Continuous fun p : Screen m × S => p.1*p.2.val)
        (by fun_prop : Continuous fun p : Screen m × S => p.2.val*p.1))
  have e : {M : Screen m | Rigid M} = (Prod.fst '' R)ᶜ := by
    ext M
    constructor
    · intro h
      rintro ⟨⟨N,Z⟩,⟨s,k⟩,rfl⟩
      have z := h Z.val s k
      have n := Z.property
      simp [S,z] at n
    · intro h Z s k
      by_contra nz
      have n : ‖‖Z‖⁻¹ • Z‖ = 1 := by
        rw [norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr nz)]
      let W : S := ⟨‖Z‖⁻¹ • Z,by simp [S,n]⟩
      apply h
      refine ⟨(M,W),⟨?_,?_⟩,rfl⟩
      · simp only [W,transpose_smul,s,smul_neg]
      · simp only [W,Matrix.mul_smul,Matrix.smul_mul,k]
  rw [e]
  exact (isClosedMap_fst_of_compactSpace _ r).isOpen_compl

end
end Theory.JacobiEvolution.Coupled.Full
