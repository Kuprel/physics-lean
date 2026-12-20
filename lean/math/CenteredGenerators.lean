import math.TracelessPowers

/-!
# Restoring the first trace

A change of symmetric generators separates the first power sum from
the centered power sums of degrees two through the rank. Translation
back by the mean recovers every original power sum.
-/
namespace Theory.MatrixOscillator.TraceBasis
noncomputable section
set_option autoImplicit false
open MvPolynomial Finset
variable {n : ℕ}

def listOfPowers (n : ℕ) (i : Fin n) : Poly (Fin n) :=
  if i.val = 0 then psum (Fin n) ℂ 1 else particlePower n (i.val+1)

def expand (n : ℕ) : Poly (Fin n) →ₐ[ℂ] Poly (Fin n) :=
  aeval (listOfPowers n)

theorem symmetric (n : ℕ) : (expand n).range ≤ symmetricSubalgebra (Fin n) ℂ := by
  rw [expand,aeval_range]
  apply Algebra.adjoin_le
  rintro _ ⟨i,rfl⟩
  rw [listOfPowers]
  split
  · rw [← restrict_trace]
    exact (class_trace _ _).symmetric
  · rw [← restrict_power]
    exact (class_center (class_trace _ _)).symmetric

variable [NeZero n]

theorem first : psum (Fin n) ℂ 1 ∈ (expand n).range :=
  ⟨X (0 : Fin n),by simp [expand,listOfPowers]⟩

theorem mean_mem : mean n ∈ (expand n).range := by
  rw [mean,← psum_one]
  exact mul_mem ((expand n).range.algebraMap_mem _) first

theorem centered_mem {k : ℕ} (h : k ≤ n) : particlePower n k ∈ (expand n).range := by
  match k with
  | 0 =>
    simp only [particlePower,pow_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    exact (expand n).range.natCast_mem _
  | 1 => rw [← restrict_power,trace_removed,map_zero]; exact zero_mem _
  | k+2 => exact ⟨X (⟨k+1,h⟩ : Fin n),by simp [expand,listOfPowers]⟩

omit [NeZero n] in
theorem shift_back (n k : ℕ) :
    psum (Fin n) ℂ k = ∑ j ∈ range (k+1),
      particlePower n j * mean n ^ (k-j) * (k.choose j : Poly (Fin n)) := by
  have e (i : Fin n) : (X i : Poly (Fin n))^k =
      ∑ j ∈ range (k+1), (X i - mean n)^j * mean n ^ (k-j) * (k.choose j : Poly (Fin n)) := by
    rw [← add_pow,sub_add_cancel]
  unfold psum
  simp_rw [e]
  rw [sum_comm]
  simp only [particlePower,sum_mul]

theorem uncentered_mem {k : ℕ} (h : k ≤ n) : psum (Fin n) ℂ k ∈ (expand n).range := by
  rw [shift_back]
  apply (expand n).range.sum_mem
  intro j hj
  have b := mem_range.mp hj
  exact mul_mem (mul_mem (centered_mem (by omega)) (pow_mem mean_mem _))
    ((expand n).range.natCast_mem _)

theorem whole_range : (expand n).range = symmetricSubalgebra (Fin n) ℂ := by
  apply le_antisymm (symmetric n)
  intro q hq
  obtain ⟨f,hf,rfl⟩ := lift_symmetric hq
  clear hq
  unfold traces at hf
  induction hf using Algebra.adjoin_induction with
  | mem f h =>
    obtain ⟨i,rfl⟩ := h
    rw [restrict_trace]
    exact uncentered_mem i.isLt
  | algebraMap c => rw [AlgHom.commutes]; exact (expand n).range.algebraMap_mem _
  | add f g _ _ a b => rw [map_add]; exact add_mem a b
  | mul f g _ _ a b => rw [map_mul]; exact mul_mem a b

end
end Theory.MatrixOscillator.TraceBasis
