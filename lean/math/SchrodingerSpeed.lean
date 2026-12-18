import math.SchrodingerVectors

/-!
# Angular speed and the Mandelstam–Tamm bound

Regulate the singular derivative of arccos by using a test vector in
the open unit ball, then take its closure. Subtract the overall phase of
a Schrödinger orbit to replace the norm of the generator by its spread.
No boundedness or discrete spectrum is required.
-/
namespace Theory.SchrodingerMath
noncomputable section
open scoped InnerProductSpace

section Sphere
open Real Set Metric
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {u v : ℝ → F}

/-- The component of a chord tangent to the unit sphere. -/
theorem tangent_estimate (unit : ∀ t, ‖u t‖ = 1) {t : ℝ} {v : F}
    (d : HasDerivAt u v t) {w : F} (hw : ‖w‖ ≤ 1) :
    |⟪w,v⟫_ℝ| ≤ √(1 - ⟪w,u t⟫_ℝ ^ 2) * ‖v‖ := by
  have tangent : ⟪u t,v⟫_ℝ = 0 := by
    have e : (fun s => ‖u s‖ ^ 2) = fun _ => (1 : ℝ) := by simp [unit]
    have f := d.norm_sq
    rw [e] at f
    linarith [f.unique (hasDerivAt_const t 1)]
  let z := w - ⟪w,u t⟫_ℝ • u t
  have projected : ⟪z,v⟫_ℝ = ⟪w,v⟫_ℝ := by
    simp [z,inner_sub_left,real_inner_smul_left,tangent]
  have small : ‖z‖ ≤ √(1 - ⟪w,u t⟫_ℝ ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    unfold z
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,unit,mul_one,sq_abs]
    nlinarith [norm_nonneg w]
  rw [← projected]
  exact (abs_real_inner_le_norm z v).trans (mul_le_mul_of_nonneg_right small (norm_nonneg _))

private theorem angle_test (unit : ∀ t, ‖u t‖ = 1) (d : ∀ t, HasDerivAt u (v t) t)
    {C : ℝ} (speed : ∀ t, ‖v t‖ ≤ C) (a b : ℝ) {w : F} (hw : ‖w‖ < 1) :
    |arccos ⟪w,u b⟫_ℝ - arccos ⟪w,u a⟫_ℝ| ≤ C * |b - a| := by
  let f (s : ℝ) := ⟪w,u s⟫_ℝ
  have small (s : ℝ) : |f s| < 1 := by
    apply lt_of_le_of_lt (abs_real_inner_le_norm w (u s))
    rwa [unit,mul_one]
  have rate (s : ℝ) : HasDerivAt (arccos ∘ f)
      (-(1 / √(1 - f s ^ 2)) * ⟪w,v s⟫_ℝ) s := by
    obtain ⟨hl,hr⟩ := abs_lt.mp (small s)
    apply (Real.hasDerivAt_arccos hl.ne' hr.ne).comp s
    simpa only [f,inner_zero_left,add_zero] using (hasDerivAt_const s w).inner ℝ (d s)
  have bound (s : ℝ) : ‖deriv (arccos ∘ f) s‖ ≤ C := by
    have hs : 0 < √(1 - f s ^ 2) := by
      apply Real.sqrt_pos.mpr
      obtain ⟨hl,hr⟩ := abs_lt.mp (small s)
      nlinarith
    rw [(rate s).deriv,Real.norm_eq_abs,abs_mul,abs_neg,abs_div,abs_one,abs_of_pos hs,
      one_div,inv_mul_le_iff₀ hs]
    exact (tangent_estimate unit (d s) hw.le).trans (mul_le_mul_of_nonneg_left (speed s) hs.le)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (rate s).differentiableAt) (fun s _ => bound s)
    (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ a) (mem_univ b)
  simpa only [Real.norm_eq_abs,Function.comp_apply,f] using h

/-- A differentiable unit vector cannot cover an angle faster than its
speed bound, including at the two poles of the angle function. -/
theorem angle_bound (unit : ∀ t, ‖u t‖ = 1) (d : ∀ t, HasDerivAt u (v t) t)
    {C : ℝ} (speed : ∀ t, ‖v t‖ ≤ C) (a b : ℝ) :
    arccos ⟪u a,u b⟫_ℝ ≤ C * |b - a| := by
  let S := {w : F | |arccos ⟪w,u b⟫_ℝ - arccos ⟪w,u a⟫_ℝ| ≤ C * |b - a|}
  have closed : IsClosed S := by
    apply isClosed_le _ continuous_const
    exact ((continuous_arccos.comp (continuous_id.inner continuous_const)).sub
      (continuous_arccos.comp (continuous_id.inner continuous_const))).abs
  have inc : ball (0 : F) 1 ⊆ S := by
    intro w hw
    exact angle_test unit d speed a b (by simpa [mem_ball] using hw)
  have take := closure_minimal inc closed
  rw [closure_ball _ one_ne_zero] at take
  have r := take (show u a ∈ closedBall (0 : F) 1 by simp [mem_closedBall,unit])
  simp only [S,mem_ofPred_eq,real_inner_self_eq_norm_sq,unit,one_pow,arccos_one,sub_zero] at r
  exact (le_abs_self _).trans r

end Sphere

section Orbit
open Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Angular distance between rays, insensitive to any scalar phase. -/
theorem ray_angle {u v : ℝ → E} (unit : ∀ t, ‖u t‖ = 1)
    (d : ∀ t, HasDerivAt u (v t) t) {C : ℝ} (speed : ∀ t, ‖v t‖ ≤ C) (a b : ℝ) :
    Real.arccos ‖⟪u a,u b⟫_ℂ‖ ≤ C * |b - a| := by
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  apply le_trans _ (angle_bound unit d speed a b)
  apply Real.arccos_le_arccos
  rw [real_inner_eq_re_inner ℂ,RCLike.re_to_complex]
  exact (le_abs_self _).trans (abs_re_le_norm _)

/-- Subtracting any constant multiple of the identity alters only phase. -/
theorem shifted_speed (F : Stone.Flow E) (x : (Stone.generator F).domain)
    (unit : ‖x.val‖ = 1) (m a b : ℝ) :
    Real.arccos ‖⟪F.U a x.val,F.U b x.val⟫_ℂ‖ ≤
      ‖Stone.generator F x - (m : ℂ) • x.val‖ * |b - a| := by
  let c (t : ℝ) := exp (↑(t * m) * I)
  have nc (t : ℝ) : ‖c t‖ = 1 := norm_exp_ofReal_mul_I _
  have dc (t : ℝ) : HasDerivAt c (c t * (m * I)) t := by
    simpa only [c,one_mul] using
      (((hasDerivAt_id' t).mul_const m).ofReal_comp.mul_const I).cexp
  let y := Stone.generator F x - (m : ℂ) • x.val
  let u (t : ℝ) := c t • F.U t x.val
  let v (t : ℝ) := c t • (-I • F.U t y)
  have d (t : ℝ) : HasDerivAt u (v t) t := by
    refine ((dc t).smul (Stone.schrodinger F x t)).congr_deriv ?_
    simp only [v,y,map_sub,map_smul,smul_sub,smul_smul]
    module
  have hu (t : ℝ) : ‖u t‖ = 1 := by simp [u,norm_smul,nc,unit]
  have hv (t : ℝ) : ‖v t‖ ≤ ‖y‖ := by simp [v,norm_smul,nc]
  have h := ray_angle hu d hv a b
  simpa only [u,inner_smul_left,inner_smul_right,norm_mul,nc,one_mul,
    Complex.norm_conj] using h

/-- Standard deviation of the possibly unbounded generator. -/
def energySpread (F : Stone.Flow E) (x : (Stone.generator F).domain) : ℝ :=
  ‖Stone.generator F x - ((⟪x.val,Stone.generator F x⟫_ℂ).re : ℂ) • x.val‖

theorem mandelstam_tamm (F : Stone.Flow E) (x : (Stone.generator F).domain)
    (unit : ‖x.val‖ = 1) (a b : ℝ) :
    Real.arccos ‖⟪F.U a x.val,F.U b x.val⟫_ℂ‖ ≤ energySpread F x * |b - a| :=
  shifted_speed F x unit (⟪x.val,Stone.generator F x⟫_ℂ).re a b

theorem orthogonal_time (F : Stone.Flow E) (x : (Stone.generator F).domain)
    (unit : ‖x.val‖ = 1) {a b : ℝ} (h : ⟪F.U a x.val,F.U b x.val⟫_ℂ = 0) :
    Real.pi / 2 ≤ energySpread F x * |b - a| := by
  simpa only [h,norm_zero,Real.arccos_zero] using mandelstam_tamm F x unit a b

end Orbit
end
end Theory.SchrodingerMath
