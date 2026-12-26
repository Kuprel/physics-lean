import math.CurvatureBranch

/-!
# Translation probabilities of curvature packets

The continuum channel uses the Fourier space L²(d⁴p). It can contribute
only through actual vacuum solutions with measurable scalar curvature.
The translation coefficient fixes its finite spectral measure uniquely.
-/

namespace Theory.CurvatureTranslations
noncomputable section
open SpinTwoSpectrum MeasureTheory Complex Filter Topology Set
open scoped ENNReal InnerProductSpace

abbrev Space := Lp ℂ 2 (volume : Measure Vec)
abbrev Shift := StrongDual ℝ Vec

def phase (L : Shift) (p : Vec) := exp (L p * I)

theorem cont_phase (L : Shift) : Continuous (phase L) := by
  unfold phase
  fun_prop

theorem shift_lp (L : Shift) (f : Space) :
    MemLp (fun p => phase L p * f p) 2 volume :=
  (Lp.memLp f).congr_norm ((cont_phase L).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (ae_of_all _ fun p => by simp [phase])

def shift (L : Shift) (f : Space) : Space := (shift_lp L f).toLp _

theorem at_point (L : Shift) (f : Space) :
    ∀ᵐ p ∂volume, shift L f p = phase L p * f p := (shift_lp L f).coeFn_toLp

def translation (L : Shift) : Space →ₗᵢ[ℂ] Space where
  toFun := shift L
  map_add' := by
    intro f g
    apply Lp.ext
    filter_upwards [at_point L (f+g),Lp.coeFn_add f g,Lp.coeFn_add (shift L f) (shift L g),
      at_point L f,at_point L g] with p h a b u v
    rw [h,a,b,Pi.add_apply,Pi.add_apply,u,v,mul_add]
  map_smul' := by
    intro c f
    apply Lp.ext
    filter_upwards [at_point L (c • f),Lp.coeFn_smul c f,Lp.coeFn_smul c (shift L f),
      at_point L f] with p h a b u
    rw [RingHom.id_apply,h,a,b,Pi.smul_apply,Pi.smul_apply,u,mul_smul_comm]
  norm_map' := by
    intro f
    rw [Lp.norm_def,Lp.norm_def]
    apply congrArg ENNReal.toReal
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable f) ?_
    filter_upwards [at_point L f] with p hp
    simp [hp,phase]

theorem law (L M : Shift) (f : Space) :
    translation (L+M) f = translation L (translation M f) := by
  apply Lp.ext
  filter_upwards [at_point (L+M) f,at_point L (shift M f),at_point M f] with p h a b
  change shift (L+M) f p = shift L (shift M f) p
  rw [h,a,b]
  simp [phase,add_mul,exp_add,mul_assoc]

theorem undo (L : Shift) (f : Space) : translation L (translation (-L) f) = f := by
  rw [← law,add_neg_cancel]
  apply Lp.ext
  filter_upwards [at_point 0 f] with p hp
  exact (show shift 0 f p = f p by simp [hp,phase])

def density (f : Space) (p : Vec) := ENNReal.ofReal (‖f p‖^2)
def measure (f : Space) : Measure Vec := volume.withDensity (density f)

theorem borel (f : Space) : Measurable (density f) :=
  ENNReal.measurable_ofReal.comp (((Lp.stronglyMeasurable f).norm.measurable).pow_const 2)

instance (f : Space) : IsFiniteMeasure (measure f) := by
  have h : MemLp (⇑f) (↑(2:ℕ)) volume := by simpa using Lp.memLp f
  have i := h.integrable_norm_pow (by norm_num)
  exact isFiniteMeasure_withDensity ((lintegral_ofReal_ne_top_iff_integrable
    i.aestronglyMeasurable (Eventually.of_forall fun _ => sq_nonneg _)).mpr i)

theorem characteristic (f : Space) (L : Shift) :
    charFunDual (measure f) L = ⟪f,translation L f⟫_ℂ := by
  rw [charFunDual_apply,measure,integral_withDensity_eq_integral_toReal_smul (borel f)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),L2.inner_def]
  apply integral_congr_ae
  filter_upwards [at_point L f] with p hp
  change _ = ⟪f p,shift L f p⟫_ℂ
  rw [hp,← smul_eq_mul (phase L p) (f p),inner_smul_right,inner_self_eq_norm_sq_to_K,density,
    ENNReal.toReal_ofReal (sq_nonneg _),Complex.real_smul,Complex.ofReal_pow,mul_comm]
  rfl

theorem detected {f : Space} {g : Vec → ℂ} (hg : Continuous g) (he : ⇑f =ᵐ[volume] g)
    {p : Vec} (hp : g p ≠ 0) : p ∈ (measure f).support := by
  rw [Measure.mem_support_iff_forall]
  intro U hU
  apply pos_iff_ne_zero.mpr
  rw [ne_eq,measure,withDensity_apply_eq_zero (borel f)]
  have h : 0 < volume ({x | g x ≠ 0} ∩ U) :=
    volume.measure_pos_of_mem_nhds (inter_mem
      (hg.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hp)) hU)
  exact (h.trans_le (measure_mono_ae (by
    filter_upwards [he] with x hx h
    refine ⟨?_,h.2⟩
    exact (ENNReal.ofReal_pos.mpr (pow_pos (norm_pos_iff.mpr (by rw [hx]; exact h.1)) 2)).ne'))).ne'

end
end Theory.CurvatureTranslations
