import math.BTZGenerator

/-!
# Causal barrier in the ingoing chart, uniform through extremality
-/
namespace Theory.BTZQuotient
open Matrix Theory.AdSGlobal Real Set
open scoped Matrix.Norms.Operator Topology
noncomputable section

open MeasureTheory Filter

variable {L G M J p q r : ℝ}

/-- u = dv/ds, w = dr/ds. When u vanishes the future radial direction
is inward. All other future causal directions have positive u. -/
def Future (L G M J r u w ω : ℝ) : Prop :=
  0 ≤ u ∧ (u = 0 → w ≤ 0) ∧ BTZ.normSq L G M J r ![u,w/r,ω] ≤ 0

theorem cone (L G M J u w ω : ℝ) (hr : 0 < r) :
    BTZ.normSq L G M J r ![u,w/r,ω] =
      2*u*w - BTZ.lapse L G M J r*u^2 + r^2*(ω-4*G*J*u/r^2)^2 := by
  simp [BTZ.normSq,BTZ.metric,BTZ.lapse,BTZ.lapseSq,Matrix.mulVec,dotProduct,
    Fin.sum_univ_three]
  field_simp
  ring

theorem Future.radial {u w ω : ℝ} (h : Future L G M J r u w ω) (hr : 0 < r) :
    w ≤ u * (BTZ.lapse L G M J r / 2) := by
  rcases h.1.eq_or_lt with hu|hu
  · rw [← hu,zero_mul]
    exact h.2.1 hu.symm
  have b := h.2.2
  rw [cone _ _ _ _ _ _ _ hr] at b
  apply le_of_mul_le_mul_left _ hu
  linarith [mul_nonneg (sq_nonneg r) (sq_nonneg (ω-4*G*J*u/r^2))]

/-- An integrating factor handles either sign of the coefficient. -/
theorem barrier {T : ℝ} (ht : 0 ≤ T) {f b d : ℝ → ℝ}
    (cf : ContinuousOn f (Icc 0 T)) (cb : ContinuousOn b (Icc 0 T))
    (hd : ∀ u ∈ Ioo 0 T, HasDerivAt f (d u) u)
    (hb : ∀ u ∈ Ioo 0 T, d u ≤ b u * f u) (h0 : f 0 ≤ 0) : f T ≤ 0 := by
  let I := fun u => ∫ s in (0:ℝ)..u, b s
  have cI : ContinuousOn I (Icc 0 T) := by
    rw [← uIcc_of_le ht] at cb ⊢
    exact intervalIntegral.continuousOn_primitive_interval (cb.integrableOn_compact isCompact_uIcc)
  have di (u) (hu : u ∈ Ioo 0 T) : HasDerivAt I (b u) u := by
    have c := cb.mono Ioo_subset_Icc_self
    exact intervalIntegral.integral_hasDerivAt_right
      (ContinuousOn.intervalIntegrable_of_Icc hu.1.le (cb.mono (Icc_subset_Icc_right hu.2.le)))
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo c u hu)
      (c.continuousAt (isOpen_Ioo.mem_nhds hu))
  let g := fun u => exp (-I u)*f u
  have dg (u) (hu : u ∈ interior (Icc 0 T)) :
      HasDerivAt g (exp (-I u)*(d u - b u*f u)) u := by
    rw [interior_Icc] at hu
    refine (((di u hu).neg.exp).fun_mul (hd u hu)).congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  have anti : AntitoneOn g (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) ((continuous_exp.comp_continuousOn cI.neg).mul cf)
      (fun u hu => (dg u hu).differentiableAt.differentiableWithinAt)
    intro u hu
    change deriv g u ≤ 0
    rw [(dg u hu).deriv]
    rw [interior_Icc] at hu
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr (hb u hu))
  have he := anti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  exact nonpos_of_mul_nonpos_right (he.trans
    (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le h0)) (exp_pos _)

theorem Radii.trapped (h : Radii L G M J p q) (hL : 0 < L) (hG : 0 < G)
    {T : ℝ} (ht : 0 ≤ T) {y u w ω : ℝ → ℝ} (h0 : y 0 ≤ p)
    (hy : ∀ s ∈ Icc 0 T, 0 < y s) (cy : ContinuousOn y (Icc 0 T))
    (cu : ContinuousOn u (Icc 0 T)) (dy : ∀ s ∈ Ioo 0 T, HasDerivAt y (w s) s)
    (hc : ∀ s ∈ Ioo 0 T, Future L G M J (y s) (u s) (w s) (ω s)) : y T ≤ p := by
  let b := fun s => u s * ((y s+p)*(y s^2-q^2)/(2*L^2*y s^2))
  have cb : ContinuousOn b (Icc 0 T) := by
    apply cu.mul
    exact ((cy.add continuousOn_const).mul ((cy.pow 2).sub continuousOn_const)).div
      (continuousOn_const.mul (cy.pow 2)) fun s hs => by
        have := hy s hs
        positivity
  apply sub_nonpos.mp
  refine barrier ht (f := fun s => y s-p) (d := w) (cy.sub continuousOn_const) cb
    (fun s hs => (dy s hs).sub_const _) ?_ (sub_nonpos.mpr h0)
  intro s hs
  have hr := hy s (Ioo_subset_Icc_self hs)
  apply ((hc s hs).radial hr).trans_eq
  rw [h.factor hL hG hr]
  unfold b
  ring

/-- A future causal signal reaches the conformal boundary at a finite
ingoing time and angle. Its angular coordinate is allowed to wind. -/
def Escapes (L G M J r : ℝ) : Prop :=
  ∃ (T : ℝ) (v y x u w ω : ℝ → ℝ) (t z : ℝ), 0 < T ∧ y 0 = r ∧
    (∀ s ∈ Ico 0 T, 0 < y s) ∧ ContinuousOn u (Ico 0 T) ∧
    (∀ s ∈ Ico 0 T, HasDerivAt v (u s) s ∧ HasDerivAt y (w s) s ∧
      HasDerivAt x (ω s) s ∧ Future L G M J (y s) (u s) (w s) (ω s)) ∧
    Tendsto v (𝓝[<] T) (𝓝 t) ∧ Tendsto x (𝓝[<] T) (𝓝 z) ∧ Tendsto y (𝓝[<] T) atTop

theorem Radii.no_escape (h : Radii L G M J p q) (hL : 0 < L) (hG : 0 < G) (hr : r ≤ p) :
    ¬ Escapes L G M J r := by
  rintro ⟨T,v,y,x,u,w,ω,t,z,ht,h0,hy,cu,d,_,_,ey⟩
  have hse : ∀ᶠ s in 𝓝[<] T, s < T := self_mem_nhdsWithin
  have hsp : ∀ᶠ s in 𝓝[<] T, 0 < s := eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds ht)
  obtain ⟨s,hs,hs',he⟩ := (hse.and (hsp.and (ey.eventually (eventually_gt_atTop p)))).exists
  have sub : Icc 0 s ⊆ Ico 0 T := fun a ha => ⟨ha.1,ha.2.trans_lt hs⟩
  exact (not_lt_of_ge (h.trapped (ω := ω) (w := w) hL hG hs'.le (h0.trans_le hr)
    (fun a ha => hy a (sub ha)) (fun a ha => (d a (sub ha)).2.1.continuousAt.continuousWithinAt)
    (cu.mono sub) (fun a ha => (d a (sub (Ioo_subset_Icc_self ha))).2.1)
    (fun a ha => (d a (sub (Ioo_subset_Icc_self ha))).2.2.2))) he

end
end Theory.BTZQuotient
