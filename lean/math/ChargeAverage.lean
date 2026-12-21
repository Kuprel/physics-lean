import math.ChargeContour

/-!
# Exponential growth of the weight and integration of Fourier modes
-/
namespace Theory.ChargeDecay
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace Classical

variable {a b m E R : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
open scoped ComplexConjugate

def normalization (a R : ℝ) := ∫ x in circle, weight a R x

theorem lower (h : b < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, 0 ≤ R → c * exp (b * R) ≤ normalization a R := by
  have p : 0 < 2*π := by positivity
  have u : Continuous fun x : ℝ => a*cos x := by fun_prop
  have v : ∀ᶠ x in 𝓝 (0:ℝ), b < a*cos x ∧ x < 2*π :=
    (u.continuousAt.eventually (lt_mem_nhds (by simpa using h))).and (gt_mem_nhds p)
  obtain ⟨c,l,w⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (v.filter_mono nhdsWithin_le_nhds)
  refine ⟨c,l,fun R t => ?_⟩
  have i : IntegrableOn (weight a R) circle :=
    (show Continuous (weight a R) by unfold weight; fun_prop).integrableOn_Ioc
  have d : Ioc 0 c ⊆ circle := fun x y => ⟨y.1,(w y).2.le⟩
  have j : (∫ _x : ℝ in Ioc 0 c, exp (b * R)) = c * exp (b*R) := by
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc,sub_zero,max_eq_left l.le]
  rw [← j]
  refine le_trans ?_ (setIntegral_mono_set i (ae_of_all _ fun x => (exp_pos _).le)
    (Eventually.of_forall d))
  apply setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne) (i.mono_set d)
    measurableSet_Ioc
  intro x y
  exact exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (w y).1.le t).trans_eq (by ring))

def mode (t E : ℝ) := Complex.exp (((t*E : ℝ):ℂ)*Complex.I)

theorem mode_norm (t E : ℝ) : ‖mode t E‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem mode_sub (t s E : ℝ) : mode (t-s) E = mode t E * conj (mode s E) := by
  unfold mode
  rw [← Complex.exp_conj,← Complex.exp_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  simp only [Complex.ofReal_mul,Complex.ofReal_sub]
  congr 1
  ring

theorem amplitude_measurable (a R : ℝ) : Measurable (fun E => amplitude a E R) := by
  let f (E x : ℝ) := (weight a R x : ℂ) * mode (R*sin x) E
  have h : Continuous (Function.uncurry f) := by
    unfold Function.uncurry f weight mode
    fun_prop
  exact (h.stronglyMeasurable.integral_prod_right (ν := volume.restrict circle)).measurable

theorem amplitude_le (a E R : ℝ) : ‖amplitude a E R‖ ≤ normalization a R := by
  change ‖∫ x in circle, (weight a R x : ℂ) * mode (R*sin x) E‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_mul,mode_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,weight,
    abs_of_pos (exp_pos _)]
  rfl

theorem swap {g : ℝ → ℂ} {C : ℝ} (u : Measurable g) (v : ∀ E, ‖g E‖ ≤ C) (a R : ℝ) :
    (∫ x in circle, (weight a R x : ℂ) * ∫ E, mode (R*sin x) E * g E ∂ν) =
    ∫ E, amplitude a E R * g E ∂ν := by
  let f (x E : ℝ) := (weight a R x : ℂ) * (mode (R*sin x) E * g E)
  have h : Measurable (Function.uncurry f) := by
    unfold Function.uncurry f weight mode
    fun_prop
  have i : Integrable (Function.uncurry f) ((volume.restrict circle).prod ν) := by
    have : IsFiniteMeasure (volume.restrict circle) := by unfold circle; infer_instance
    refine (integrable_const (exp |a*R| * C)).mono' h.aestronglyMeasurable ?_
    filter_upwards with ⟨x,E⟩
    simp only [Function.uncurry,f,norm_mul,mode_norm,one_mul,Complex.norm_real,
      Real.norm_eq_abs,weight,abs_of_pos (exp_pos _)]
    exact mul_le_mul (exp_le_exp.mpr (by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))) (v E)
      (norm_nonneg _) (exp_pos _).le
  simp_rw [← integral_const_mul]
  refine (integral_integral_swap (f := f) i).trans ?_
  unfold f amplitude mode
  simp_rw [← mul_assoc,integral_mul_const]

end
end Theory.ChargeDecay
