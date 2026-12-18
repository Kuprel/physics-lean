import math.AdSNullSection

/-!
# The conformal boundary as the visible part of the null cone
-/
namespace Theory.PoincareAdS
noncomputable section
open Set Real Filter
open scoped Topology

variable {n : ℕ} {L : ℝ}

def closureSection (n : ℕ) (L : ℝ) : Set (Ambient n) :=
  {x | plus x = L ∧ quad x ≤ 0}

theorem in_section (h : 0 < L) (z : ℝ) (q : Boundary n) :
    sectionPoint L z q ∈ closureSection n L :=
  ⟨plus_section _ _ _, by rw [quad_section h]; exact neg_nonpos.mpr (sq_nonneg _)⟩

/-- After multiplication by z/L, the closed upper half-space gives
all causal vectors with plus = L, including the limiting null section. -/
def closedChart (n : ℕ) (h : 0 < L) : Ici (0:ℝ) × Boundary n ≃ₜ closureSection n L where
  toFun p := ⟨sectionPoint L p.1.val p.2,in_section h _ _⟩
  invFun x := (⟨√(-quad x.val),sqrt_nonneg _⟩,parallel x.val)
  left_inv p := by
    refine Prod.ext (Subtype.ext ?_) rfl
    dsimp only
    rw [quad_section h, neg_neg, sqrt_sq p.1.2]
  right_inv x := by
    apply Subtype.ext
    dsimp only
    symm
    refine positive_ext (x.2.1.symm ▸ h) (x.2.1.trans (plus_section _ _ _).symm) rfl ?_
    rw [quad_section h,sq_sqrt (neg_nonneg.mpr x.2.2),neg_neg]
  continuous_toFun := by
    exact Continuous.subtype_mk ((section_continuous L).comp
      (continuous_fst.subtype_val.prodMk continuous_snd)) _
  continuous_invFun := by fun_prop

theorem boundary_limit (h : 0 < L) (q : Boundary n) :
    Tendsto (fun z : ℝ => (z/L) • embed L z q) (𝓝[>] 0) (𝓝 (sectionPoint L 0 q)) := by
  have c : Continuous (fun z : ℝ => sectionPoint L z q) :=
    (section_continuous L).comp (continuous_id.prodMk continuous_const)
  refine (c.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : 0 < z := hz
  rw [embed,smul_smul,show z/L*(L/z) = 1 by field_simp,one_smul]

def Visible (x : Ambient n) := quad x = 0 ∧ 0 < plus x

def Ray (L : ℝ) (x : Ambient n) (q : Boundary n) :=
  ∃ r : ℝ, 0 < r ∧ x = r • sectionPoint L 0 q

theorem visible_iff (h : 0 < L) (x : Ambient n) :
    Visible x ↔ ∃! q, Ray L x q := by
  constructor
  · rintro ⟨he,hp⟩
    refine ⟨chart L x,⟨plus x / L,by positivity,?_⟩,?_⟩
    · apply positive_ext hp
      · rw [plus_smul,plus_section,div_mul_cancel₀ _ h.ne']
      · rw [parallel_smul,parallel_section,chart,smul_smul,
          show plus x/L*(L/plus x) = 1 by field_simp,one_smul]
      · simp [quad_smul,quad_section h,he]
    · rintro q ⟨r, hr, e⟩
      rw [e, chart, plus_smul, plus_section, parallel_smul, parallel_section, smul_smul,
        show L/(r*L)*r = 1 by field_simp, one_smul]
  · rintro ⟨q,⟨r,hr,rfl⟩,_⟩
    exact ⟨by simp [quad_smul,quad_section h],by rw [plus_smul,plus_section]; positivity⟩
/-- The time argument is continuous throughout the patch and its
visible conformal boundary. The missing meridian is on the other side. -/
theorem time_slit {x : Ambient n} (hq : quad x ≤ 0) (hx : 0 < plus x) :
    x.1 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases h : x.1.im = 0
  · left
    rw [quad_light] at hq
    have hh : 0 ≤ eta (parallel x) := by simpa [eta,parallel,h] using squares_nonneg x.2.2
    have p : 0 ≤ minus x := nonneg_of_mul_nonneg_right (by nlinarith : 0 ≤ plus x * minus x) hx
    unfold minus at p
    unfold plus at hx
    linarith
  exact Or.inr h

def liftPatch (n : ℕ) (L : ℝ) (x : patch n L) : Unwrapped n := (x.val.1.arg,x.val.2)

theorem lift_range (x : patch n L) : (liftPatch n L x).1 ∈ Ioo (-π) π := by
  have hq : quad x.val ≤ 0 := x.2.1.trans_le (neg_nonpos.mpr (sq_nonneg _))
  have h := Complex.mem_slitPlane_iff.mp (time_slit hq x.2.2)
  exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_lt_pi_iff.mpr (h.imp_left le_of_lt)⟩

theorem continuous_lift : Continuous (liftPatch n L) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hq : quad x.val ≤ 0 := x.2.1.trans_le (neg_nonpos.mpr (sq_nonneg _))
  exact ((Complex.continuousAt_arg (time_slit hq x.2.2)).comp
    (f := fun p : patch n L => p.val.1) (continuous_subtype_val.fst.continuousAt)).prodMk_nhds continuous_subtype_val.snd.continuousAt

theorem projects_lift (h : 0 < L) (x : patch n L) :
    (projection n h (liftPatch n L x)).val = x.val := by
  let y : hyperboloid n L := ⟨x.val,x.2.1⟩
  have e : (↑(angle h y) : ℂ).arg = x.val.1.arg := by
    change ((radius L x.val.2)⁻¹ • x.val.1).arg = _
    rw [Complex.real_smul, Complex.arg_real_mul _ (inv_pos.mpr (radius_pos h _))]
  have he : wind (liftPatch n L x) = (globalChart n h).symm y := by
    refine Prod.ext ?_ rfl
    change Circle.exp x.val.1.arg = angle h y
    rw [← e, Circle.exp_arg]
  rw [projection, Function.comp_apply, he, Homeomorph.apply_symm_apply]

theorem unique_lift (h : 0 < L) (x : patch n L) (p : Unwrapped n)
    (ht : p.1 ∈ Ioo (-π) π) (he : (projection n h p).val = x.val) :
    p = liftPatch n L x := by
  have e := (globalChart n h).injective (show projection n h p = projection n h (liftPatch n L x)
    from Subtype.ext (he.trans (projects_lift h x).symm))
  have a : Circle.exp p.1 = Circle.exp (liftPatch n L x).1 := congrArg Prod.fst e
  have b := congrArg (fun z : Circle => (z:ℂ).arg) a
  rw [Circle.arg_exp ht.1 ht.2.le,Circle.arg_exp (lift_range x).1 (lift_range x).2.le] at b
  exact Prod.ext b (congrArg (fun z : Circle × Space n => z.2) e)

/-- Unit-time normalization of a null ray on the global boundary. -/
def cylinder (τ : ℝ) (x : Space n) : Ambient n := (Circle.exp τ, x)

theorem cylinder_visible {x : Space n} (hx : spaceSq x = 1) (τ : ℝ) :
    Visible (cylinder τ x) ↔ 0 < cos τ + x.1 := by
  simp [Visible, cylinder, quad, plus, hx, Circle.coe_exp]

/-- On the principal sheet the visible conformal boundary is the open
diamond |τ| + θ < π. Its edge, where plus vanishes, is excluded. -/
theorem diamond (h : 0 < L) {x : Space n} (hx : spaceSq x = 1)
    {τ : ℝ} (ht : |τ| ≤ π) :
    (∃! q, Ray L (cylinder τ x) q) ↔ |τ| + arccos x.1 < π := by
  have hw : |x.1| ≤ 1 := by
    unfold spaceSq at hx
    nlinarith [squares_nonneg x.2, sq_abs x.1,abs_nonneg x.1]
  have hc := strictAntiOn_cos.lt_iff_gt
    (show π - arccos x.1 ∈ Icc 0 π from
      ⟨sub_nonneg.mpr (arccos_le_pi _), sub_le_self _ (arccos_nonneg _)⟩) ⟨abs_nonneg τ,ht⟩
  rw [cos_pi_sub,cos_arccos (abs_le.mp hw).1 (abs_le.mp hw).2,cos_abs] at hc
  rw [← visible_iff h,cylinder_visible hx,← lt_sub_iff_add_lt,← hc]
  constructor <;> intro <;> linarith


end
end Theory.PoincareAdS
