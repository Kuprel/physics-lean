import math.MassKernel
import math.MassAverage

/-!
# Readings of the damped energy variable z = exp(−tE)

The positive measure lives on invariant mass. At each mass, average
over the continuous energy threshold first. These arguments need
neither a finite total mass nor a density for the outer measure.
-/
namespace Theory.MassUV
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Filter MassProfile

def damp (t E : ℝ) := exp (-t*E)
def innerRead (t x : ℝ) : Reading :=
  sample (volume.restrict (Ioi x)) (shell t x) (damp t)
def averaged (μ : Measure ℝ) (t : ℝ) : Reading :=
  fun f => ∫ x, innerRead t x f ∂μ

structure Law (F : ℝ → ℝ) (μ : Measure ℝ) : Prop where
  support : μ (Iio 0) = 0
  integrable : ∀ t : ℝ, 0 < t → Integrable (kernel t) μ
  value : ∀ t : ℝ, 0 < t → F t = ∫ x, kernel t x ∂μ

variable {F : ℝ → ℝ} {μ : Measure ℝ} {x t : ℝ} {g : ℝ → ℝ}

theorem at_positive_time (a : 0 ≤ x) (p : 0 < t) :
    IntegrableOn (shell t x) (Ioi x) := by
  have h : IntegrableOn (fun E : ℝ => E * exp (-t*E)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1:ℝ) < 1)
      (by norm_num : (0:ℝ) < 1) p
  apply (h.mono_set (Ioi_subset_Ioi a)).mono' (by unfold shell; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y k
  have q : 0 ≤ y := a.trans (le_of_lt k)
  rw [shell,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right
    (Real.sqrt_le_iff.mpr ⟨q,sub_le_self _ (sq_nonneg x)⟩) (exp_pos _).le

theorem damp_mem (a : 0 ≤ x) (p : 0 < t) :
    ∀ᵐ E ∂volume.restrict (Ioi x), damp t E ∈ Icc (0:ℝ) 1 := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with E h
  exact ⟨(exp_pos _).le,exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.le) (a.trans (le_of_lt h)))⟩

theorem inner_positive (a : 0 ≤ x) (p : 0 < t) : Positive (innerRead t x) :=
  positive_sample (at_positive_time a p)
    (Eventually.of_forall (fun _ => by unfold shell; positivity))
    (by unfold damp; fun_prop) (damp_mem a p)

theorem inner_measurable (t : ℝ) (c : Continuous g) :
    StronglyMeasurable (fun x => innerRead t x g) := by
  let h := fun q : ℝ × ℝ => shell t q.1 q.2 * g (damp t q.2)
  let s := {q : ℝ × ℝ | q.1 < q.2}
  have b : MeasurableSet s := measurableSet_lt measurable_fst measurable_snd
  have d : Continuous h := by unfold h shell damp; fun_prop
  have k := (d.stronglyMeasurable.indicator b).integral_prod_right' (ν := volume)
  convert k using 1
  funext y
  rw [innerRead,sample,← integral_indicator measurableSet_Ioi]
  congr 1

theorem Law.inner_integrable (r : Law F μ) (p : 0 < t) (c : Continuous g) :
    Integrable (fun x => innerRead t x g) μ := by
  obtain ⟨K,b⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn c.continuousOn
  apply ((r.integrable t p).mul_const K).mono' (inner_measurable t c).aestronglyMeasurable
  filter_upwards [MassLaplace.supported.mp r.support] with y a
  exact sample_bound (at_positive_time a p) (Eventually.of_forall
    (fun _ => by unfold shell; positivity)) (damp_mem a p) b

theorem Law.positive (r : Law F μ) (p : 0 < t) : Positive (averaged μ t) :=
  positive_average (A := innerRead t)
    ((MassLaplace.supported.mp r.support).mono fun _ a => inner_positive a p)
    (fun _ => r.inner_integrable p)

theorem inner_moment (x t : ℝ) (n : ℕ) :
    innerRead t x (fun z => z^n) = kernel ((n+1:ℝ)*t) x := by
  unfold innerRead sample kernel
  apply setIntegral_congr_fun measurableSet_Ioi
  intro E _
  simp only [shell,damp,mul_assoc,← Real.exp_natCast_mul,← Real.exp_add]
  congr 2
  ring

theorem Law.moment (r : Law F μ) (p : 0 < t) (n : ℕ) :
    averaged μ t (fun z => z^n) = F ((n+1:ℝ)*t) := by
  rw [r.value _ (by positivity)]
  exact integral_congr_ae (Eventually.of_forall fun x => inner_moment x _ n)

end
end Theory.MassUV
