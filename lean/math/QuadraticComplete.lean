import math.QuadraticIdentification

/-!
# The zero-family exception and a complete invariant

If every leg is zero the preparation sector is just the vacuum sector.
The colour count then drops out of the scalar data. Otherwise overlaps
at levels one and two already determine the entire comparison.
-/
namespace Theory.QuadraticWords
noncomputable section
set_option autoImplicit false
open PairRemoval SingletFamilies SingletLoops SingletMinor
open PacketFamily (Act Stationary)
open scoped InnerProductSpace

variable {H K H' E I : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {x : I → H} {x' : I → H'} {f : Prep I → K} {g : Prep I → E} {t u : ℂ}
  (m : Model t x f) (n : Model u x' g)

include m in
theorem Model.recolor (a : ∀ i, x i = 0) (c : ‖u‖ ≤ 1) : Model u x f := by
  refine ⟨c,⟨?_,m.realizes.distinct⟩,m.total⟩
  intro l p q
  rw [m.realizes.same]
  cases l with
  | zero => simp [kernel,series,value,deficit]
  | succ l =>
    rw [peel_kernel,peel_kernel]
    simp only [closeValue,tieValue,Function.comp_apply,a,inner_zero_left,zero_mul,mul_zero,
      Finset.sum_const_zero,zero_add]

include m n in
theorem complete_low (b : LowWords f g) : EqualWords f g := by
  have d := packet_gram m.realizes n.realizes b
  by_cases a : ∀ i, x i = 0
  · exact gram_words (m.recolor a n.contraction) n rfl d
  push Not at a
  obtain ⟨i,p⟩ := a
  exact gram_words m n (parameter m.realizes n.realizes b p) d

variable [CompleteSpace K] [CompleteSpace E] [CompleteSpace H] [CompleteSpace H']
  {α : Act I} (h : Stationary α x) (k : Stationary α x')

theorem complete_invariant :
    SameData m n h k ↔ (t = u ∨ ∀ i, x i = 0) ∧
      ∀ i j, ⟪x i,x j⟫_ℂ = ⟪x' i,x' j⟫_ℂ := by
  rw [source_iff_words]
  constructor
  · intro b
    refine ⟨or_iff_not_imp_left.mpr ?_,packet_gram m.realizes n.realizes b.low⟩
    intro d i
    exact of_not_not fun a => d (parameter m.realizes n.realizes b.low a)
  rintro ⟨a|a,d⟩
  · exact gram_words m n a d
  exact gram_words (m.recolor a n.contraction) n rfl d

end
end Theory.QuadraticWords
