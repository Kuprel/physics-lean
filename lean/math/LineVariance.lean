import math.LineCommutator

/-!
# The covariance determinant and its equality condition

Use centered vectors and their complex inner product. No second
application of a position or derivative operator occurs.
-/
namespace Theory.Line
open Complex CanonicalDomains
open scoped InnerProductSpace
noncomputable section

def determinant (f q p : H) := variance f q * variance f p - covariance f q p ^ 2

def spread (f u : H) := Real.sqrt (variance f u)

theorem spread_eq (f u : H) : spread f u = ‖centered f u‖ :=
  Real.sqrt_sq (norm_nonneg _)

namespace FiniteMoments

variable {s : ℝ} {f q p : H} (h : FiniteMoments s f q p)
include h

theorem centered_inner : ⟪centered f q,centered f p⟫_ℂ =
    ⟪q,p⟫_ℂ - (mean f q : ℂ) * mean f p := by
  have e : ⟪q,f⟫_ℂ = (mean f q : ℂ) := (graph_pair _ h.pos h.pos).trans h.q_mean.symm
  simp only [centered,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
    conj_ofReal,e,h.unit,← h.p_mean]
  ring

theorem cross_im : (⟪centered f q,centered f p⟫_ℂ).im = s/2 := by
  simp [h.centered_inner,h.commutator]

theorem norm_identity :
    ‖⟪centered f q,centered f p⟫_ℂ‖ ^ 2 = covariance f q p ^ 2 + s^2 / 4 := by
  rw [Complex.sq_norm,Complex.normSq_apply,h.cross_im,covariance]
  ring

theorem determinant_bound : s^2/4 ≤ determinant f q p := by
  have e := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ)
    (centered f q) (centered f p)) 2
  rw [h.norm_identity,mul_pow] at e
  unfold determinant variance
  linarith

theorem nonzero (hs : s ≠ 0) : centered f q ≠ 0 ∧ centered f p ≠ 0 := by
  have a := h.cross_im
  constructor <;> intro e <;> simp [e] at a <;> apply hs <;> linarith

theorem equality_iff (hs : s ≠ 0) : determinant f q p = s^2/4 ↔
    ∃ c : ℂ, centered f p = c • centered f q := by
  obtain ⟨hq,hp⟩ := h.nonzero hs
  have a := norm_inner_eq_norm_iff (𝕜 := ℂ) hq hp
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    h.norm_identity,mul_pow] at a
  unfold determinant variance
  constructor
  · intro he
    obtain ⟨c,_,hc⟩ := a.mp (by linarith)
    exact ⟨c,hc⟩
  · rintro ⟨c,hc⟩
    have hz : c ≠ 0 := fun e => hp (by rw [hc,e,zero_smul])
    have he := a.mpr ⟨c,hz,hc⟩
    linarith

theorem slope_im {c : ℂ} (hc : centered f p = c • centered f q) :
    c.im * variance f q = s/2 := by
  have e := h.cross_im
  rw [hc,inner_smul_right,inner_self_eq_norm_sq_to_K] at e
  simpa [variance,← Complex.ofReal_pow] using e

omit h in
theorem affine {c : ℂ} (hc : centered f p = c • centered f q) :
    p = c • q + ((mean f p : ℂ) - c * mean f q) • f := by
  unfold centered at hc
  rw [smul_sub,smul_smul,sub_eq_iff_eq_add] at hc
  refine hc.trans ?_
  rw [sub_smul]
  abel

theorem equality_of_affine (hs : s ≠ 0) {c d : ℂ} (he : p = c • q + d • f) :
    determinant f q p = s^2/4 := by
  have hm : (mean f p : ℂ) = c * mean f q + d := by
    rw [h.p_mean,he,inner_add_right,inner_smul_right,inner_smul_right,h.unit,mul_one,h.q_mean]
  apply (h.equality_iff hs).mpr
  refine ⟨c,?_⟩
  rw [centered,centered,hm,he,add_smul,smul_sub,smul_smul]
  abel

theorem product_bound : |s|/2 ≤ spread f q * spread f p := by
  rw [spread_eq,spread_eq]
  have e := h.determinant_bound
  unfold determinant variance at e
  have ne := mul_nonneg (norm_nonneg (centered f q)) (norm_nonneg (centered f p))
  apply le_of_sq_le_sq _ ne
  rw [mul_pow,div_pow,sq_abs]
  nlinarith [sq_nonneg (covariance f q p)]

theorem product_eq (hs : 0 ≤ s) : spread f q * spread f p = s/2 ↔
    determinant f q p = s^2/4 ∧ covariance f q p = 0 := by
  rw [spread_eq,spread_eq,← sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (div_nonneg hs (by norm_num)),mul_pow]
  have e := h.determinant_bound
  unfold determinant variance at *
  constructor
  · intro he
    have z : covariance f q p = 0 := by nlinarith [sq_nonneg (covariance f q p)]
    exact ⟨by rw [z]; linarith,z⟩
  · rintro ⟨he,hz⟩
    rw [hz] at he
    linarith

end FiniteMoments
end
end Theory.Line
