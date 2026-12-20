import math.Schwarzschild

/-!
# The Schwarzschild escape threshold in three spatial dimensions

Work in the regular ingoing chart. Escape means that the radius of one
future causal signal tends to infinity. We allow all angular velocities.
An exponential comparison handles signals starting exactly on the horizon.
-/
namespace Theory.Spherical
noncomputable section
set_option autoImplicit false
open Real Set Filter Schwarzschild

variable {m r s u w : ℝ} {X : Fin 4 → ℝ}

theorem speed (h : FutureCausal m r s X) : X 1 ≤ X 0 * lapse m r⁻¹ / 2 := by
  have d := advanced_time h
  obtain ⟨a,b⟩ := h
  rw [form_eq] at a b
  rcases d.eq_or_lt with e|e
  · simp [future,ingoingRay,outgoingRay,← e] at b
    rw [←e]
    linarith
  apply le_of_mul_le_mul_left _ e
  linarith [sq_nonneg (r*X 2),sq_nonneg (r*s*X 3)]

theorem radial (hu : 0 < u) :
    FutureCausal m r s ![u,w,0,0] ↔ w ≤ u * lapse m r⁻¹ / 2 := by
  refine ⟨speed,fun h => ?_⟩
  constructor <;> rw [form_eq] <;> simp [future,ingoingRay,outgoingRay]
  · linarith [mul_le_mul_of_nonneg_left h hu.le]
  · linarith

theorem maximum (hu : 0 < u) :
    IsGreatest {v | ∃ Y : Fin 4 → ℝ, FutureCausal m r s Y ∧ Y 0 = u ∧ Y 1 = v}
      (u * lapse m r⁻¹ / 2) := by
  refine ⟨⟨![u,_,0,0], (radial hu).mpr le_rfl,rfl,rfl⟩,?_⟩
  rintro _ ⟨Y,hY,rfl,rfl⟩
  exact speed hY

def Signal (m r : ℝ) (γ U : ℝ → Fin 4 → ℝ) : Prop :=
  γ 0 1 = r ∧ ∀ t, 0 ≤ t → HasDerivAt γ (U t) t ∧ 0 < γ t 1 ∧
    γ t 2 ∈ Ioo 0 π ∧ FutureCausal m (γ t 1) (sin (γ t 2)) (U t)

def Escapes (m r : ℝ) : Prop :=
  ∃ γ U, Signal m r γ U ∧ Tendsto (fun t => γ t 1) atTop atTop

theorem comparison (hm : 0 < m) (hr : 0 < r) (h : FutureCausal m r s X) :
    X 1 - X 0 / (4*m) * (r-2*m) ≤ 0 := by
  apply sub_nonpos.mpr
  refine (speed h).trans ?_
  have hn := mul_nonneg (advanced_time h) (sq_nonneg (r-2*m))
  unfold lapse
  field_simp
  linarith

theorem monotone_weight (hm : 0 < m) {γ U : ℝ → Fin 4 → ℝ} (h : Signal m r γ U) :
    AntitoneOn (fun t => exp (-(γ t 0)/(4*m)) * (γ t 1-2*m)) (Ici 0) := by
  let f := fun t => exp (-(γ t 0)/(4*m)) * (γ t 1-2*m)
  have hd (t : ℝ) (ht : t ∈ Ici (0:ℝ)) :
      HasDerivAt f (exp (-(γ t 0)/(4*m)) * (U t 1 - U t 0/(4*m)*(γ t 1-2*m))) t := by
    have d := hasDerivAt_pi.mp (h.2 t ht).1
    refine ((((d 0).neg.div_const (4*m)).exp).fun_mul ((d 1).sub_const _)).congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
  intro t ht
  have ht' := interior_subset ht
  change deriv f t ≤ 0
  rw [(hd t ht').deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
    (comparison hm (h.2 t ht').2.1 (h.2 t ht').2.2.2)

theorem barrier (hm : 0 < m) {γ U : ℝ → Fin 4 → ℝ} (h : Signal m r γ U) (hi : r ≤ 2*m)
    {t : ℝ} (ht : 0 ≤ t) : γ t 1 ≤ 2*m := by
  have b := monotone_weight hm h (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  simp only [h.1] at b
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (b.trans
    (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr hi))) (exp_pos _))

theorem outgoing (hm : 0 < m) (hr : 2*m < r) : Escapes m r := by
  have rp : 0 < r := by linarith
  let a := lapse m r⁻¹ / 2
  have ha : 0 < a := by
    unfold a lapse
    rw [div_pos_iff_of_pos_right (by norm_num),sub_pos,←div_eq_mul_inv,div_lt_one rp]
    exact hr
  refine ⟨fun t => ![t,r+a*t,π/2,0],fun _ => ![1,a,0,0],⟨by simp,?_⟩,?_⟩
  · intro t ht
    have hy : r ≤ r+a*t := le_add_of_nonneg_right (mul_nonneg ha.le ht)
    refine ⟨?_,rp.trans_le hy,⟨pi_div_two_pos,show π/2 < π by linarith [pi_pos]⟩,(radial one_pos).mpr ?_⟩
    · apply hasDerivAt_pi.mpr
      intro i
      fin_cases i
      · exact hasDerivAt_id' t
      · simpa using (((hasDerivAt_id' t).const_mul a).const_add r)
      · exact hasDerivAt_const t _
      · exact hasDerivAt_const t _
    simp only [Matrix.cons_val_one,Matrix.cons_val_zero,one_mul]
    have inv : (r+a*t)⁻¹ ≤ r⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le rp hy
    unfold a lapse
    exact div_le_div_of_nonneg_right (sub_le_sub_left
      (mul_le_mul_of_nonneg_left inv (by positivity)) _) (by norm_num)
  · exact tendsto_atTop_add_const_left _ _
      (tendsto_id.const_mul_atTop ha)

theorem escape_iff (hm : 0 < m) : Escapes m r ↔ 2*m < r := by
  refine ⟨?_,outgoing hm⟩
  rintro ⟨γ,U,h,hy⟩
  obtain ⟨t,ht,he⟩ := ((eventually_ge_atTop (0:ℝ)).and (hy.eventually
    (eventually_gt_atTop (2*m)))).exists
  exact lt_of_not_ge fun hi => he.not_ge (barrier hm h hi ht)

end
end Theory.Spherical
