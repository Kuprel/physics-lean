import math.AreaCapacity

/-!
# Physical-process first law for a nonextremal horizon pencil

Units c=1. Start at the bifurcation cut, with affine parameter t.
The boost field is κ t k. Use the twist-free null focusing equation
with the Einstein source and the shear norm σ. Retain both quadratic
corrections and allow the area weight in the heat flux to vary.
-/
namespace Theory.PhysicalProcess
noncomputable section
open Real Set MeasureTheory

structure Pencil where
  A : ℝ → ℝ
  θ : ℝ → ℝ
  σ : ℝ → ℝ
  T : ℝ → ℝ

namespace Pencil
variable (P : Pencil)

def heat (κ L : ℝ) := κ * ∫ t in (0 : ℝ)..L, t * P.A t * P.T t
def correction (t : ℝ) := t * P.A t * (P.σ t ^ 2 - P.θ t ^ 2 / 2)
def primitive (t : ℝ) := P.A t - t * P.A t * P.θ t

structure Focusing (G L : ℝ) : Prop where
  length : 0 ≤ L
  area : ∀ t ∈ Icc 0 L, HasDerivAt P.A (P.A t * P.θ t) t
  expansion : ∀ t ∈ Icc 0 L, HasDerivAt P.θ
    (-(P.θ t)^2 / 2 - P.σ t ^ 2 - 8 * π * G * P.T t) t
  stress : ContinuousOn P.T (Icc 0 L)
  shear : ContinuousOn P.σ (Icc 0 L)
  settled : P.θ L = 0

variable {P} {G L ε D κ : ℝ}

theorem Focusing.identity (h : P.Focusing G L) (t : ℝ) (ht : t ∈ Icc 0 L) :
    HasDerivAt P.primitive (8 * π * G * (t * P.A t * P.T t) + P.correction t) t := by
  have ha := h.area t ht
  refine (ha.fun_sub (((hasDerivAt_id' t).fun_mul ha).fun_mul (h.expansion t ht))).congr_deriv ?_
  unfold correction
  ring

theorem Focusing.integrated (h : P.Focusing G L) (κ : ℝ) :
    κ * (P.A L - P.A 0) - 8 * π * G * P.heat κ L =
      κ * ∫ t in (0 : ℝ)..L, P.correction t := by
  have ha : ContinuousOn P.A (Icc 0 L) :=
    fun t ht => (h.area t ht).continuousAt.continuousWithinAt
  have he : ContinuousOn P.θ (Icc 0 L) :=
    fun t ht => (h.expansion t ht).continuousAt.continuousWithinAt
  have ht : IntervalIntegrable (fun t => t * P.A t * P.T t) volume 0 L :=
    ((continuousOn_id.mul ha).mul h.stress).intervalIntegrable_of_Icc h.length
  have hr : ContinuousOn P.correction (Icc 0 L) := by
    unfold correction
    exact (continuousOn_id.mul ha).mul ((h.shear.pow 2).sub ((he.pow 2).div_const _))
  have hi := ht.const_mul (8 * π * G)
  have hc := hr.intervalIntegrable_of_Icc h.length (μ := volume)
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := L) (f := P.primitive)
    (fun t ht => h.identity t (by rwa [uIcc_of_le h.length] at ht)) (hi.add hc)
  rw [intervalIntegral.integral_add hi hc, intervalIntegral.integral_const_mul] at eq
  simp only [primitive, h.settled, mul_zero, zero_mul, sub_zero] at eq
  unfold heat
  linear_combination -κ * eq

/-- An absolute derivative bound on the area can be checked before
dividing by a Jacobi determinant. The strict margin precludes a caustic. -/
structure Small (P : Pencil) (L D ε : ℝ) : Prop where
  speed : 0 ≤ D
  margin : D * L < P.A 0
  derivative : ∀ t ∈ Icc 0 L, |deriv P.A t| ≤ D
  expansion : ∀ t ∈ Icc 0 L, |P.θ t| ≤ ε
  shear : ∀ t ∈ Icc 0 L, |P.σ t| ≤ ε

theorem no_caustic (h : P.Focusing G L) (hs : P.Small L D ε)
    {t : ℝ} (ht : t ∈ Icc 0 L) : 0 < P.A t ∧ P.A t ≤ 2 * P.A 0 := by
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (h.area x hx).differentiableAt)
    (fun x hx => by rw [Real.norm_eq_abs]; exact hs.derivative x hx)
    (convex_Icc 0 L) (left_mem_Icc.mpr h.length) ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1, abs_le] at hh
  constructor <;> linarith [hs.margin, mul_le_mul_of_nonneg_left ht.2 hs.speed]

theorem error (h : P.Focusing G L) (hs : P.Small L D ε) {t : ℝ} (ht : t ∈ Icc 0 L) :
    |P.correction t| ≤ L * (2 * P.A 0) * (ε^2 + ε^2 / 2) := by
  obtain ⟨ha,hu⟩ := no_caustic h hs ht
  have he : P.θ t ^ 2 ≤ ε^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hs.expansion t ht) 2
  have hv : P.σ t ^ 2 ≤ ε^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hs.shear t ht) 2
  rw [correction, abs_mul, abs_mul, abs_of_pos ha, abs_of_nonneg ht.1]
  apply mul_le_mul (mul_le_mul ht.2 hu ha.le h.length) _ (abs_nonneg _)
    (mul_nonneg h.length (ha.le.trans hu))
  rw [abs_le]
  constructor <;> linarith [sq_nonneg (P.θ t), sq_nonneg (P.σ t), sq_nonneg ε]

/-- The physical-process first law with a uniform second-order remainder. -/
theorem first_law (h : P.Focusing G L) (hs : P.Small L D ε) (hk : 0 < κ) :
    |κ * (P.A L - P.A 0) - 8 * π * G * P.heat κ L| ≤
      3 * κ * L^2 * P.A 0 * ε^2 := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := L)
    (f := P.correction) (C := L * (2 * P.A 0) * (ε^2 + ε^2/2)) (by
      intro t ht
      rw [uIoc_of_le h.length] at ht
      rw [Real.norm_eq_abs]
      exact error h hs ⟨ht.1.le,ht.2⟩)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg h.length] at hi
  rw [h.integrated κ, abs_mul, abs_of_pos hk]
  exact (mul_le_mul_of_nonneg_left hi hk.le).trans_eq (by ring)

open Raychaudhuri LightSheets

/-- Derive focusing from the Jacobi equation. A uniform determinant
speed bound rules out zeros before applying any inverse matrix. -/
theorem from_deviation (J V K : ℝ → Screen)
    (hlen : 0 ≤ L) (dev : ∀ t ∈ Icc 0 L, Deviation J V K t)
    (ha : P.A = fun t => (J t).det) (he : P.θ = expansion J V)
    (hσ : ∀ t ∈ Icc 0 L, (shear (deformation J V t) * shear (deformation J V t)).trace = P.σ t ^ 2)
    (ht : ∀ t ∈ Icc 0 L, twist (deformation J V t) = 0)
    (source : ∀ t ∈ Icc 0 L, (K t).trace = 8 * π * G * P.T t)
    (hT : ContinuousOn P.T (Icc 0 L)) (hc : ContinuousOn P.σ (Icc 0 L))
    (settled : P.θ L = 0) (small : P.Small L D ε) : P.Focusing G L := by
  have hd (x : ℝ) (hx : x ∈ Icc 0 L) : DifferentiableAt ℝ P.A x := by
    rw [ha]
    simp only [Matrix.det_fin_two]
    have h := (hasDerivAt_matrix_iff ..).mp (dev x hx).velocity
    exact (((h 0 0).fun_mul (h 1 1)).fun_sub ((h 0 1).fun_mul (h 1 0))).differentiableAt
  have hn (x : ℝ) (hx : x ∈ Icc 0 L) : (J x).det ≠ 0 := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le hd
      (fun t ht => by rw [Real.norm_eq_abs]; exact small.derivative t ht)
      (convex_Icc 0 L) (left_mem_Icc.mpr hlen) hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hx.1, abs_le] at h
    change (fun t => (J t).det) x ≠ 0
    rw [← ha]
    exact ne_of_gt (by linarith [small.margin, mul_le_mul_of_nonneg_left hx.2 small.speed])
  refine ⟨hlen, ?_, ?_, hT, hc, settled⟩
  · intro t h
    rw [ha, he, mul_comm]
    exact area_rate J V t (dev t h).velocity (hn t h)
  · intro t h
    have eq := raychaudhuri_two J V K t (dev t h) (hn t h)
    rw [ht t h, zero_mul, Matrix.trace_zero, sub_zero, hσ t h, source t h, ← he, ← neg_div] at eq
    exact eq

end Pencil
end
end Theory.PhysicalProcess
