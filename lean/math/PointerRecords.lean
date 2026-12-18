import math.PurePointer

/-!
# Reading the invariant slots

For a positive matrix the support equation for a slot is equivalent to
zero branch weight in every other slot. Under the no-leakage equations
the entire classical record distribution is independent of the iterate.
-/
namespace Theory.Pointer
open Matrix Measurement QuantumChannels
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {N I J : Type*} [Fintype N] [DecidableEq N] [Fintype I] [Fintype J]
  {K : J → Matrix N N ℂ} {P : I → Matrix N N ℂ} {ρ : Matrix N N ℂ}

omit [DecidableEq N] [Fintype I] in
/-- Two strictly positive entries cannot be supported on a singleton.
This also applies to records of nonprojective measurements. -/
theorem two_branches (B : I → Matrix N N ℂ) (ρ : Matrix N N ℂ)
    (h : ∃ i j, i ≠ j ∧ 0 < (branch B ρ i).trace.re ∧ 0 < (branch B ρ j).trace.re) :
    ¬ ∃ k, ∀ j, j ≠ k → (branch B ρ j).trace.re = 0 := by
  obtain ⟨i,j,ne,hi,hj⟩ := h
  rintro ⟨k,hk⟩
  by_cases e : i = k
  · exact hj.ne' (hk j (e ▸ ne.symm))
  · exact hi.ne' (hk i e)

theorem support_iff (h : Projective P) (hp : ρ.PosSemidef) (k : I) :
    P k * ρ = ρ ↔ ∀ i, i ≠ k → (branch P ρ i).trace.re = 0 := by
  constructor
  · intro a i hi
    rw [h.branch_trace,trace_mul_comm,← a,← Matrix.mul_assoc,h.orthogonal i k hi,
      zero_mul,trace_zero,Complex.zero_re]
  · intro a
    have e (i : I) (hi : i ≠ k) : P i * ρ = 0 := by
      let D := CFC.sqrt ρ
      have hd : Dᴴ * D = ρ := by
        rw [show Dᴴ = D from (CFC.sqrt_nonneg ρ).posSemidef.isHermitian]
        exact CFC.sqrt_mul_sqrt_self _ hp.nonneg
      have gram : (D * P i)ᴴ * (D * P i) = branch P ρ i := by
        rw [h.branch_formula,conjTranspose_mul,(h.hermitian i).eq,
          ← Matrix.mul_assoc,Matrix.mul_assoc (P i),hd]
      have zero : D * P i = 0 := by
        apply trace_conjTranspose_mul_self_eq_zero_iff.mp
        have hn := Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self (D * P i)).trace_nonneg
        exact Complex.ext (by rw [gram,a i hi,Complex.zero_re]) hn.2.symm
      have z := congrArg conjTranspose zero
      rw [conjTranspose_mul,(h.hermitian i).eq,conjTranspose_zero] at z
      rw [← hd,← Matrix.mul_assoc,z,zero_mul]
    calc
      _ = ∑ i, P i * ρ := (Finset.sum_eq_single k (fun i _ => e i) (by simp)).symm
      _ = ρ := by rw [← Matrix.sum_mul,h.complete,Matrix.one_mul]

theorem record_weights (h : Projective P) (hk : ∑ j, (K j)ᴴ * K j = 1)
    (leak : ∀ i j, (1 - P i) * K j * P i = 0) (ρ : Matrix N N ℂ) (i : I) (n : ℕ) :
    (branch P ((evolve K)^[n] ρ) i).trace = (branch P ρ i).trace := by
  rw [h.branch_trace,h.branch_trace,weights h hk ((pointer_slots h K).mpr leak)]

theorem persistent_record (h : Projective P) (hk : ∑ j, (K j)ᴴ * K j = 1)
    (leak : ∀ i j, (1 - P i) * K j * P i = 0)
    (pos : ∃ i j, i ≠ j ∧ 0 < (branch P ρ i).trace.re ∧ 0 < (branch P ρ j).trace.re)
    (n : ℕ) :
    (¬ ∃ k, P k * (evolve K)^[n] ρ = (evolve K)^[n] ρ) ∧
    (¬ ∃ k, ∀ i, i ≠ k → (branch P ((evolve K)^[n] ρ) i).trace.re = 0) := by
  obtain ⟨i,j,ne,hi,hj⟩ := pos
  constructor
  · rw [h.branch_trace] at hi hj
    exact unconditioned h hk ((pointer_slots h K).mpr leak) ne hi hj n
  · apply two_branches
    exact ⟨i,j,ne,by rw [record_weights h hk leak]; exact hi,
      by rw [record_weights h hk leak]; exact hj⟩

end
end Theory.Pointer
