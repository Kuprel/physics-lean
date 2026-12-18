import math.WernerVisibility

/-!
# Applying a rounding certificate at the Werner threshold

This implication isolates what has to be established by the harmonic
argument and the integer verifier. All finite normalized real functionals
must be covered. The result does not assume a bound on K.
-/
namespace Theory.WernerBound
open GrothendieckThree WernerLocality
noncomputable section

/-- Q is the vector optimum and s is the score at the tested directions.
L is the first coefficient of a realizable sign correlation. The other
coefficients c have harmonic scores H at the vector optimizer. -/
theorem rounding {r s Q L : ℝ} {ι : Type*} [Fintype ι] (c H : ι → ℝ)
    (hr : 0 ≤ r) (hq : 0 ≤ Q) (hs : s ≤ Q)
    (signs : L*Q + ∑ j, c j * H j ≤ 1)
    (variation : ∀ j, |H j| ≤ Q) (margin : r + ∑ j, |c j| ≤ L) :
    r*s ≤ 1 := by
  have hb : -(∑ j, |c j|)*Q ≤ ∑ j, c j * H j := by
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have h : |c j * H j| ≤ |c j| * Q := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (variation j) (abs_nonneg _)
    exact (abs_le.mp h).1
  nlinarith only [signs,hb,mul_le_mul_of_nonneg_right margin hq,
    mul_le_mul_of_nonneg_left hs hr]

def Certificate (r : ℝ) : Prop :=
  ∀ (m n : ℕ) (a : Fin m → Dir) (b : Fin n → Dir)
    (F : Table m n →ₗ[ℝ] ℝ), Valid F →
    ∃ (Q L : ℝ) (c H : Fin 3999 → ℝ),
      0 ≤ Q ∧ F (dots a b) ≤ Q ∧ L*Q + ∑ j, c j * H j ≤ 1 ∧
      (∀ j, |H j| ≤ Q) ∧ r + ∑ j, |c j| ≤ L

theorem transfer {r : ℝ} (hr : 0 ≤ r) (cert : Certificate r) :
    ProjectorLocal (NoisyBell.state r) ∧ r ≤ projectiveVisibility := by
  have h : AllLocal r := by
    intro m n a b
    apply (dual _).mpr
    intro F hf
    obtain ⟨Q,L,c,H,hq,hs,hl,hv,hm⟩ := cert m n a b F hf
    rw [map_smul,smul_eq_mul]
    exact rounding c H hr hq hs hl hv hm
  have hbound := (threshold hr).mp h
  exact ⟨(projective_threshold hr).mpr hbound, certified.1.symm ▸ hbound⟩

end
end Theory.WernerBound
