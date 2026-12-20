import math.TracePartitions

/-!
# The quotient by products of lower traces

Above the rank there is no remaining generator. At or below the
rank, every state of positive charge is a multiple of one trace
modulo the span of products. Nonvanishing needs a separate argument.
-/
namespace Theory.MatrixOscillator.Slater
noncomputable section
set_option autoImplicit false
open Submodule
variable {p n : ℕ}

theorem dichotomy {ks : List ℕ} (h : allowedParts n ks) (e : ks.sum = p) :
    ks = [p] ∨ allowedParts (p-1) ks := by
  match ks with
  | [] => right; simp [allowedParts]
  | [k] => left; simp_all
  | k::l::ks =>
    right
    have hk := (h k (by simp)).1
    have hl := (h l (by simp)).1
    simp only [List.sum_cons] at e
    intro i hi
    refine ⟨(h i hi).1,?_⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · omega
    have := List.le_sum_of_mem hi
    simp only [List.sum_cons] at this
    omega

theorem quotient {q : Poly (Fin n)} (hq : q ∈ graded n p) :
    ∃ c : ℂ, q - c • parts n [p] ∈ plural n p := by
  induction hq using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨ks,hks,e,rfl⟩ := hf
    rcases dichotomy hks e with rfl | h
    · exact ⟨1,by simp⟩
    exact ⟨0,by rw [zero_smul,sub_zero]; exact subset_span ⟨ks,h,e,rfl⟩⟩
  | zero => exact ⟨0,by simp⟩
  | add x y _ _ a b =>
    obtain ⟨c,h⟩ := a
    obtain ⟨d,k⟩ := b
    refine ⟨c+d,?_⟩
    rw [add_smul,add_sub_add_comm]
    exact add_mem h k
  | smul c x _ a =>
    obtain ⟨d,h⟩ := a
    refine ⟨c*d,?_⟩
    rw [mul_smul,← smul_sub]
    exact (plural _ _).smul_mem _ h

theorem exhausted (h : n < p) : graded n p ≤ plural n p := by
  apply span_le.mpr
  rintro _ ⟨ks,hks,e,rfl⟩
  refine subset_span ⟨ks,?_,e,rfl⟩
  exact fun i hi => ⟨(hks i hi).1,le_trans (hks i hi).2 (by omega)⟩

theorem above_rank [NeZero n] (h : n < p) : parts n [p] ∈ plural n p := by
  apply exhausted h
  apply graded_span (parts_mem _)
  simpa using parts_grade n [p]

end
end Theory.MatrixOscillator.Slater
