import FromAxioms.LocalAverages

/-! # From L² directional derivatives to a uniform translation estimate -/
namespace FromAxioms.LocalAverages
open MeasureTheory Set Metric Filter
noncomputable section

def shift (h : X) : Wave →ₗᵢ[ℝ] Wave :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_add_right volume h)

theorem rep (f : Wave) (h : X) : ∀ᵐ x, shift h f x = f (x+h) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume h)

theorem shift_zero (f : Wave) : shift 0 f = f := by
  apply Lp.ext
  filter_upwards [rep f 0] with x hx using (by simpa using hx)

theorem shift_add (f : Wave) (a b : X) : shift a (shift b f) = shift (a+b) f := by
  apply Lp.ext
  filter_upwards [rep (shift b f) a, rep f (a+b),
    (measurePreserving_add_right volume a).quasiMeasurePreserving.ae (rep f b)]
    with x hx hy hz
  exact hx.trans ((show shift b f (x+a) = f (x+a+b) from hz).trans
    (by rw [add_assoc];exact hy.symm))

/-- A bound on the kinetic quadratic form bounds the squared derivative
in each direction by that energy times the squared direction length. -/
def Kinetic (f : Wave) (C : ℝ) :=
  ∀ h : X, ∃ d : Wave, HasDerivAt (fun t : ℝ => shift (t • h) f) d 0 ∧ ‖d‖^2 ≤ C * ‖h‖^2

theorem translation {f : Wave} {C : ℝ} (hf : Kinetic f C) (h : X) :
    ‖f - shift h f‖^2 ≤ C * ‖h‖^2 := by
  obtain ⟨d,hd,hb⟩ := hf h
  have hder (t : ℝ) :
      HasDerivAt (fun s : ℝ => shift (s • h) f) (shift (t • h) d) t := by
    have hs : HasDerivAt (fun s : ℝ => shift ((s-t) • h) f) d t := by
      have hdt : HasDerivAt (fun s : ℝ => shift (s • h) f) d (t-t) := by rwa [sub_self]
      exact hdt.comp_sub_const t t
    have hh := (shift (t • h)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hs
    have eq : (fun s : ℝ => shift (s • h) f) =
        (shift (t • h)) ∘ (fun s : ℝ => shift ((s-t) • h) f) := by
      funext s
      rw [Function.comp_apply,shift_add,← add_smul,add_sub_cancel]
    rw [eq]
    exact hh
  have hw := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := 0) (b := 1) (C := ‖d‖) (fun t _ => (hder t).hasDerivWithinAt)
    (fun t _ => (shift (t • h)).norm_map d |>.le) 1 (by simp)
  simp only [one_smul,zero_smul,shift_zero,sub_zero,mul_one] at hw
  rw [norm_sub_rev]
  exact (pow_le_pow_left₀ (norm_nonneg _) hw 2).trans hb

def changeSq (f : Wave) (x h : X) := ‖f x - f (x+h)‖^2

theorem change_eq (f : Wave) (h : X) :
    (fun x => changeSq f x h) =ᵐ[volume] fun x => ‖(f - shift h f) x‖^2 := by
  filter_upwards [rep f h, Lp.coeFn_sub f (shift h f)] with x hx hy
  simp only [changeSq,hy,Pi.sub_apply,hx]

theorem translate_average {f : Wave} {C r : ℝ} (hf : Kinetic f C)
    (hc : 0 ≤ C) (hr : 0 < r) :
    Integrable (fun x => ∫ h in ball (0:X) (2*r), changeSq f x h) ∧
    (∫ x, ∫ h in ball (0:X) (2*r), changeSq f x h) ≤
      volume.real (ball (0:X) r) * (32*C*r^2) := by
  let B := ball (0:X) (2*r)
  have hmeas : StronglyMeasurable (Function.uncurry (changeSq f)) := by
    have hm := (Lp.stronglyMeasurable f).measurable
    exact ((hm.comp measurable_fst).sub
      (hm.comp (measurable_fst.add measurable_snd))).norm.pow_const 2 |>.stronglyMeasurable
  have bound (h) (hh : h ∈ B) : (∫ x, changeSq f x h) ≤ C * (2*r)^2 := by
    rw [integral_congr_ae (change_eq f h),mass]
    exact (translation hf h).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hh).le _) hc)
  have hint : Integrable (Function.uncurry (changeSq f)) (volume.prod (volume.restrict B)) := by
    rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun h => (square _).congr (change_eq f h).symm,?_⟩
    refine Integrable.mono' (integrableOn_const (C := C*(2*r)^2) measure_ball_lt_top.ne)
      (hmeas.norm.integral_prod_left.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with h hh
    simp only [Function.uncurry,changeSq,Real.norm_of_nonneg (sq_nonneg _)]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact bound h hh
  refine ⟨hint.integral_prod_left,?_⟩
  rw [integral_integral_swap hint]
  refine (setIntegral_mono_on hint.integral_prod_right (integrableOn_const measure_ball_lt_top.ne)
    measurableSet_ball bound).trans ?_
  rw [setIntegral_const, smul_eq_mul, volume_ratio hr]
  exact le_of_eq (by ring)
end
end FromAxioms.LocalAverages
