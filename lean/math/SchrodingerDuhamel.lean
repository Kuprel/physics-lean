import math.SchrodingerDriven

/-!
# Duhamel's formula between two driven evolutions

The free generator can be unbounded and both starting vectors arbitrary.
The comparison uses mixed inner products, so the time derivative of the
individual original states need not exist. The resulting norm estimate
has no exponential growth factor.
-/
namespace Theory.SchrodingerMath.Interaction
noncomputable section
open Complex Stone Series Filter Topology intervalIntegral
open scoped InnerProductSpace
variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (F : Flow E) {V W : ℝ → E →L[ℂ] E} {T A : D → E} {ψ φ : ℝ → E}

/-- A mixed product differentiates to just the difference of the
perturbations. They need not commute with each other or the free group. -/
theorem mixed (b : Tests F T A) (h : Drive V) (k : Regular W)
    (p : Tested T A V ψ) (q : Tested T A W φ) (t : ℝ) :
    HasDerivAt (fun s => ⟪ψ s,φ s⟫_ℂ) (-I * ⟪ψ t,W t (φ t) - V t (φ t)⟫_ℂ) t := by
  have d := (to_picture F b h.regular p t).inner ℂ (to_picture F b k q t)
  have e : ⟪V t (ψ t),φ t⟫_ℂ = ⟪ψ t,V t (φ t)⟫_ℂ := h.symmetric t _ _
  simp only [inner_smul_left,inner_smul_right,map_neg,conj_I,neg_neg,rotate_apply,
    pull,← F.add,add_neg_cancel,F.zero,LinearIsometryEquiv.inner_map_map,e] at d
  refine d.congr_deriv ?_
  rw [inner_sub_right]
  ring

theorem move_start (h : Drive V) (s t : ℝ) (x y : E) :
    ⟪x,unitary F h s t y⟫_ℂ = ⟪unitary F h t s x,y⟫_ℂ := by
  rw [← (unitary F h s t).inner_map_map (unitary F h t s x) y,
    unitary_apply _ _ s t (unitary F h t s x),unitary_apply _ _ t s x,backwards F h]

theorem start_continuous (h : Drive V) (t : ℝ) (x : E) :
    Continuous (fun s => unitary F h s t x) := by
  refine continuous_iff_continuousAt.mpr fun a => ?_
  have c : Continuous (fun s => unitary F h a s x) :=
    (solves F (domain_tests F) h.regular a x).1
  have e (s : ℝ) : dist (unitary F h s t x) (unitary F h a t x) =
      dist x (unitary F h a s x) := by
    rw [← (unitary F h s t).isometry.dist_eq x (unitary F h a s x)]
    simp only [unitary_apply,compose F h]
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  simp_rw [e]
  have ca := (continuous_const.dist c : Continuous (fun s => dist x (unitary F h a s x))).tendsto a
  simpa only [unitary_apply,Interaction.initial F h.regular,dist_self] using ca

theorem start_curve (h : Drive V) (t : ℝ) {u : ℝ → E} (hu : Continuous u) :
    Continuous (fun s => unitary F h s t (u s)) :=
  Regular.apply (L := fun s => (unitary F h s t).toLinearIsometry.toContinuousLinearMap)
    (start_continuous F h t) hu

/-- An exact vector identity on both forward and backward intervals. -/
theorem duhamel (b : Tests F T A) (h : Drive V) (k : Regular W)
    (q : Tested T A W φ) (a t : ℝ) :
    φ t - unitary F h a t (φ a) =
      ∫ s in a..t, unitary F h s t (-I • (W s (φ s) - V s (φ s))) := by
  let f (s : ℝ) := unitary F h s t (-I • (W s (φ s) - V s (φ s)))
  have cf : Continuous f :=
    start_curve F h t (continuous_const.smul ((k.apply q.1).sub (h.regular.apply q.1)))
  apply ext_inner_left ℂ
  intro y
  have p : Tested T A V (fun s => unitary F h t s y) := solves F b h.regular t y
  have d (s : ℝ) : HasDerivAt (fun r => ⟪unitary F h t r y,φ r⟫_ℂ) (innerSL ℂ y (f s)) s := by
    unfold f
    rw [innerSL_apply_apply,move_start F h,inner_smul_right]
    exact mixed F b h k p q s
  have e := integral_eq_sub_of_hasDerivAt (a := a) (b := t) (fun s _ => d s)
    (((innerSL ℂ y).continuous.comp cf).intervalIntegrable _ _)
  rw [(innerSL ℂ y).intervalIntegral_comp_comm (cf.intervalIntegrable a t),
    innerSL_apply_apply,unitary_apply _ _ t t y,Interaction.initial F h.regular] at e
  rw [inner_sub_right,move_start F h]
  exact e.symm

/-- Uniform bound on the discrepancy along just the second orbit. -/
theorem comparison (b : Tests F T A) (h : Drive V) (k : Regular W)
    (p : Tested T A V ψ) (q : Tested T A W φ) (a t : ℝ) {C : ℝ}
    (hc : ∀ s ∈ Set.uIcc a t, ‖W s (φ s) - V s (φ s)‖ ≤ C) :
    dist (ψ t) (φ t) ≤ dist (ψ a) (φ a) + C * |t-a| := by
  have e : ψ t = unitary F h a t (ψ a) :=
    congrFun (Interaction.unique F b h p (solves F b h.regular a _)
      (Interaction.initial F h.regular a _).symm) t
  refine (dist_triangle (ψ t) (unitary F h a t (φ a)) (φ t)).trans ?_
  rw [e,(unitary F h a t).isometry.dist_eq,dist_comm (unitary F h a t (φ a)),dist_eq_norm_sub (φ t),
    duhamel F b h k q a t]
  apply add_le_add_right
  apply norm_integral_le_of_norm_le_const
  intro s hs
  rw [LinearIsometryEquiv.norm_map,norm_smul,norm_neg,norm_I,one_mul]
  exact hc s (Set.Ioc_subset_Icc_self hs)

end
end Theory.SchrodingerMath.Interaction
