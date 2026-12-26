import math.EventConformal

/-!
# Normalized null rays give actual local coordinates

The projection of a normalized column onto the tangent factor has
identity derivative in the intrinsic tangent space. In any linear basis
of that space it therefore gives a smooth local chart.
-/

namespace Theory.EventGeometry.Cone
noncomputable section
open Set Filter Topology Module
open scoped ContDiff

variable {E : Type*} {D : Table E} {p : E} {V W : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

theorem profile_smooth (p : E) {f : E → ℝ} (m : f ∈ profiles D) : SmoothAt D p f := by
  intro X _ _ c x hx h
  induction m using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨a,rfl⟩ := m
    exact h a
  | zero => exact contDiffAt_const
  | add _ _ _ _ a b => exact a.add b
  | smul r _ _ a => exact contDiffAt_const.smul a

theorem scalar_smooth (b : Balanced D) (h : FiniteRank D)
    (l : Dual ℝ (profiles D)) (p : E) : SmoothAt D p (l ∘ point D) := by
  let _ : FiniteDimensional ℝ (profiles D) := h
  have onto : Function.Surjective (form b) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp
      (LinearMap.ker_eq_bot.mp (nondegenerate b).ker_eq_bot)
  obtain ⟨u,rfl⟩ := onto l
  intro X _ _ c x e a
  simp only [Function.comp_def,apply_point]
  exact (profile_smooth p u.property c x e a).neg.div_const _

theorem linear_smooth (b : Balanced D) (h : FiniteRank D)
    (L : profiles D →ₗ[ℝ] V) (p : E) : SmoothAt D p (L ∘ point D) := by
  let e := (finBasis ℝ V).equivFun
  have a : SmoothAt D p (e ∘ L ∘ point D) := by
    intro X _ _ c x ec hc
    exact contDiffAt_pi.mpr (fun i =>
      scalar_smooth b h (((LinearMap.proj i).comp e.toLinearMap).comp L) p c x ec hc)
  have z : SmoothAt D p (e.symm ∘ e ∘ L ∘ point D) :=
    SmoothAt.comp (f := e ∘ L ∘ point D) (g := ⇑e.symm) a
      e.symm.toContinuousLinearEquiv.contDiff.contDiffAt
  rw [show e.symm ∘ e ∘ L ∘ point D = L ∘ point D by ext; simp] at z
  intro X _ _ c x t u
  exact z c x t u

namespace Frame
variable (F : Frame D p) (h : rank D = dimension D p + 2) (A : V ≃ₗ[ℝ] Tangent D p)

def locate (x : E) : V := A.symm (F.position h x)

omit [FiniteDimensional ℝ V] in
@[simp] theorem locate_base : F.locate h A p = 0 := by simp [locate]

theorem smooth {x : E} (s : F.scale x ≠ 0) : SmoothAt D x (F.locate h A) := by
  intro X _ _ c y e hc
  have t : ContDiffAt ℝ ∞ (F.scale ∘ c) y := (hc F.partner).div_const _
  have ne : (F.scale ∘ c) y ≠ 0 := by rw [Function.comp_apply,e]; exact s
  have v := linear_smooth F.balanced F.finite (A.symm.toLinearMap.comp (F.project h)) x c y e hc
  simp only [locate,position,Function.comp_def,map_smul]
  exact (t.inv ne).smul v

omit [FiniteDimensional ℝ V] in
theorem derivative (c : Path D p) :
    HasDerivAt (F.locate h A ∘ c.run) (A.symm c.velocity) 0 := by
  let _ : FiniteDimensional ℝ (profiles D) := F.finite
  let J := A.symm.toLinearMap.comp (F.project h)
  have a : Tendsto c.run (𝓝[≠] 0) (near D p) := by
    simpa only [c.through] using c.plot.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have l := ((F.scale_cont p).comp a).inv₀ (by rw [F.scale_base]; exact one_ne_zero)
  have v := (J.continuous_of_finiteDimensional.tendsto _).comp
    (velocity_limit F.balanced F.finite c)
  have w := l.smul v
  have g : J (lift F.balanced F.finite p c.velocity) = A.symm c.velocity := by
    change A.symm (F.project h (F.L c.velocity)) = _
    rw [F.project_lift]
  rw [g,F.scale_base,inv_one,one_smul] at w
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply w.congr'
  filter_upwards with t
  simp only [Function.comp_apply,zero_add,c.through,map_zero,smul_zero,sub_zero,slope,
    J,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,map_smul,map_sub,project_base,locate,position]
  rw [smul_comm]

theorem localTest (C : Patch D p W) : LocalTest D p (F.locate h A) := by
  let L := (C.tangentEquiv.trans A.symm).toContinuousLinearEquiv
  have s : SmoothAt D p (F.locate h A) := F.smooth h A (by simp)
  apply C.rechart (f := F.locate h A) s L
  have d := (((C.smooth_iff (f := F.locate h A)).mp s).differentiableAt (by simp)).hasFDerivAt
  apply d.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  let c := fun t : ℝ => C.read p + t • v
  have dc : HasDerivAt c v 0 := by
    simpa [c] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (C.read p))
  have t : HasFDerivAt (F.locate h A ∘ C.write)
      (fderiv ℝ (F.locate h A ∘ C.write) (C.read p)) (c 0) := by
    simp only [c,zero_smul,add_zero]; exact d
  have y := F.derivative h A (C.line v)
  rw [C.line_velocity] at y
  exact (t.comp_hasDerivAt 0 dc).unique y

omit [FiniteDimensional ℝ V] in
theorem flat (x y : E) (hx : F.scale x ≠ 0) (hy : F.scale y ≠ 0) :
    D x y = F.scale x * F.scale y *
      F.r.square (A (F.locate h A x - F.locate h A y)) := by
  rw [locate,locate,map_sub,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,
    F.formula h hx hy]

end Frame
end
end Theory.EventGeometry.Cone
