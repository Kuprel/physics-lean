import math.LaplaceRamp

/-!
# The sharp interval readings of the mass and the reference law

The comparison density integrates to a quadratic. The original law
is only required to be finite after exponential damping.
-/
namespace Theory.LaplaceCount
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real MassUV

variable {F G : ℝ → ℝ} {μ : Measure ℝ} {a b t x : ℝ}

def cut (a : ℝ) := (Iic a).indicator (fun _ => (1:ℝ))

theorem finite_cut (r : LaplaceTests.Represents F μ) (a : ℝ) :
    Integrable (cut a) μ := by
  have u := (r.finite 1 zero_lt_one).measure_ge_lt_top (exp_pos (-a))
  apply (integrable_indicator_iff measurableSet_Iic).mpr
  refine integrableOn_const (ne_top_of_le_ne_top u.ne (measure_mono ?_))
  intro y q
  change exp (-a) ≤ exp (-1*y)
  rw [neg_one_mul]
  exact exp_le_exp.mpr (neg_le_neg q)

theorem cut_integral (μ : Measure ℝ) (a : ℝ) : (∫ y, cut a y ∂μ) = μ.real (Iic a) :=
  integral_indicator_one measurableSet_Iic

theorem interval (p : 0 < t) (y : ℝ) (a : ℝ) :
    cut a (t*y) = cut (a/t) y := by
  simp only [cut,indicator,Iic,mem_ofPred_eq,le_div_iff₀ p,mul_comm t y]

theorem bracket (r : LaplaceTests.Represents F μ) (p : 0 < t) (h : a < b) :
    μ.real (Iic (a/t)) ≤ heated μ t (ramp a b) ∧
    heated μ t (ramp a b) ≤ μ.real (Iic (b/t)) := by
  have i := integrable_sample (w:=damp t) (r.finite t p)
    (ae_of_all _ fun _ => (exp_pos _).le) (by unfold damp; fun_prop)
    (damp_range r p) (ramp_cont a b)
  have j (y : ℝ) : cut (a/t) y ≤ damp t y*ramp a b (damp t y) ∧
      damp t y*ramp a b (damp t y) ≤ cut (b/t) y := by
    rw [← interval p y,← interval p y,damp,neg_mul]
    exact ramp_bounds h (t*y)
  rw [← cut_integral,← cut_integral]
  exact ⟨integral_mono (finite_cut r _) i (fun y => (j y).1),
    integral_mono i (finite_cut r _) (fun y => (j y).2)⟩

theorem model_cut (p : 0 < a) :
    IntegrableOn (fun y => y*cut a y) (Ioi 0) ∧
    (∫ y in Ioi (0:ℝ), y*cut a y) = a^2/2 := by
  have e : (fun y => y*cut a y) = (Iic a).indicator (fun y => y) := by
    funext y
    by_cases v : y ∈ Iic a <;> simp [cut,v]
  rw [e,IntegrableOn,integrable_indicator_iff measurableSet_Iic,IntegrableOn,
    Measure.restrict_restrict measurableSet_Iic,integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic,show Iic a ∩ Ioi 0 = Ioc 0 a by ext; simp [and_comm]]
  refine ⟨(continuous_id'.integrableOn_Icc.mono_set Ioc_subset_Icc_self),?_⟩
  rw [← intervalIntegral.integral_of_le p.le,integral_id]
  ring

theorem model_bracket (p : 0 < a) (h : a < b) :
    a^2/2 ≤ model (ramp a b) ∧ model (ramp a b) ≤ b^2/2 := by
  have i := integrable_sample model_finite model_nonneg (by unfold damp; fun_prop)
    (damp_mem le_rfl one_pos) (ramp_cont a b)
  have j : ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)),
      y*cut a y ≤ y*exp (-y)*ramp a b (damp 1 y) ∧
      y*exp (-y)*ramp a b (damp 1 y) ≤ y*cut b y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y q
    rw [damp,neg_one_mul,mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left (ramp_bounds h y).1 (mem_Ioi.mp q).le,
      mul_le_mul_of_nonneg_left (ramp_bounds h y).2 (mem_Ioi.mp q).le⟩
  rw [← (model_cut p).2,← (model_cut (p.trans h)).2]
  exact ⟨integral_mono_ae (model_cut p).1 i (j.mono fun _ w => w.1),
    integral_mono_ae i (model_cut (p.trans h)).1 (j.mono fun _ w => w.2)⟩

end
end Theory.LaplaceCount
