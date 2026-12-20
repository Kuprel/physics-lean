import math.LatitudeModes

/-!
# Diagonalizing the linearized scalar equations

The starting equations for the internal metric trace H and potential
coefficient B are (3.11) and (3.12) in Lee, Minwalla, Rangamani and
Seiberg, https://arxiv.org/abs/hep-th/9806074. Here μ is the eigenvalue
of the AdS box. The sphere contributes minus k(k+4).
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false

def light (k : ℝ) := k*(k-4)
def heavy (k : ℝ) := (k+4)*(k+8)

def firstResidual (k μ : ℝ) (B H : ℂ) :=
  (μ - (eigen 2 k:ℂ)) * B - 4/5 * H

def secondResidual (k μ : ℝ) (B H : ℂ) :=
  (μ - (eigen 2 k:ℂ) - 32) * H - 80 * eigen 2 k * B

def Mixed (k μ : ℝ) (B H : ℂ) :=
  firstResidual k μ B H = 0 ∧ secondResidual k μ B H = 0

theorem diagonal (k μ : ℝ) (B H : ℂ) :
    secondResidual k μ B H - 10*((k:ℂ)+4)*firstResidual k μ B H =
      (μ - (light k:ℂ)) * (H - 10*((k:ℂ)+4)*B) ∧
    secondResidual k μ B H + 10*k*firstResidual k μ B H =
      (μ - (heavy k:ℂ)) * (H + 10*k*B) := by
  unfold firstResidual secondResidual eigen light heavy
  push_cast
  constructor <;> ring

theorem mixed_iff {k : ℝ} (hk : 2 ≤ k) (μ : ℝ) (B H : ℂ) :
    Mixed k μ B H ↔
      (μ = light k ∨ H = 10*((k:ℂ)+4)*B) ∧
      (μ = heavy k ∨ H = -10*k*B) := by
  obtain ⟨s,t⟩ := diagonal k μ B H
  rw [neg_mul,neg_mul,← add_eq_zero_iff_eq_neg,← sub_eq_zero (a := H),
    ← Complex.ofReal_inj (z := μ) (w := light k),
    ← Complex.ofReal_inj (z := μ) (w := heavy k),
    ← sub_eq_zero (a := (μ:ℂ)),← sub_eq_zero (a := (μ:ℂ)),
    ← mul_eq_zero,← mul_eq_zero,← s,← t]
  constructor
  · rintro ⟨a,b⟩
    simp [a,b]
  · rintro ⟨a,b⟩
    have hz : (20:ℂ)*(k+2) ≠ 0 := by
      have p : 0 < k+2 := by linarith
      exact mul_ne_zero (by norm_num) (by exact_mod_cast p.ne')
    have e : firstResidual k μ B H = 0 := by
      apply (mul_eq_zero.mp (show 20*((k:ℂ)+2)*firstResidual k μ B H = 0 by
        linear_combination b - a)).resolve_left hz
    rw [e,mul_zero,sub_zero] at a
    exact ⟨e,a⟩

theorem spectrum {k : ℝ} (hk : 2 ≤ k) (μ : ℝ) :
    (∃ B H, (B ≠ 0 ∨ H ≠ 0) ∧ Mixed k μ B H) ↔ μ = light k ∨ μ = heavy k := by
  constructor
  · rintro ⟨B,H,h,e⟩
    rcases (mixed_iff hk _ _ _).mp e with ⟨a|a,b|b⟩
    · exact Or.inl a
    · exact Or.inl a
    · exact Or.inr b
    have z : B = 0 := by
      have p : 0 < k+2 := by linarith
      have d : (20:ℂ)*(k+2) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast p.ne')
      exact (mul_eq_zero.mp (show 20*((k:ℂ)+2)*B = 0 by linear_combination b - a)).resolve_left d
    simp [a,z] at h
  · rintro (rfl|rfl)
    · exact ⟨-1,10*k,Or.inl (by norm_num),(mixed_iff hk _ _ _).mpr ⟨Or.inl rfl,Or.inr (by ring)⟩⟩
    · exact ⟨1,10*((k:ℂ)+4),Or.inl one_ne_zero,
        (mixed_iff hk _ _ _).mpr ⟨Or.inr (by ring),Or.inl rfl⟩⟩

end
end Theory.KaluzaKlein
