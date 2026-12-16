import Mathlib

/-!
# Extracting an area factor from a finite Wilson integral

A centre rotation can kill every term missing a column through the surface.
First isolate the analytic part of this argument. Work in the uniform norm
so the error estimate survives integration and division by the partition function.
-/

namespace FromAxioms.Wilson
noncomputable section
open MeasureTheory Filter Topology Asymptotics NormedSpace
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {ι : Type*}

theorem integrable (μ : Measure Ω) [IsFiniteMeasure μ] (f : C(Ω,ℝ)) :
    Integrable f μ := f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def avg (μ : Measure Ω) [IsProbabilityMeasure μ] : C(Ω,ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    (show C(Ω,ℝ) →ₗ[ℝ] ℝ from
      { toFun := fun f => ∫ x, f x ∂μ
        map_add' := fun f g => integral_add (integrable μ f) (integrable μ g)
        map_smul' := fun r f => integral_smul r f }) 1
    (fun f => by
      simpa using (norm_integral_le_of_norm_le_const (μ := μ)
        (f := fun x => f x) (Eventually.of_forall (ContinuousMap.norm_coe_le_norm f))))

theorem avg_one (μ : Measure Ω) [IsProbabilityMeasure μ] : avg μ 1 = 1 := by
  change (∫ _ : Ω, (1:ℝ) ∂μ) = 1
  simp

def weight (A : C(Ω,ℝ)) (t : ℝ) := exp (t • A)

omit [MeasurableSpace Ω] [BorelSpace Ω] in
theorem weight_apply (A : C(Ω,ℝ)) (t : ℝ) (x : Ω) : weight A t x = Real.exp (t * A x) :=
  (map_exp (ContinuousMap.evalAlgHom ℝ ℝ x) (ContinuousMap.evalCLM ℝ (M := ℝ) x).continuous (t • A)).trans
    (congrFun Real.exp_eq_exp_ℝ.symm _)

omit [MeasurableSpace Ω] [BorelSpace Ω] in
theorem slope_diff (A : C(Ω,ℝ)) : DifferentiableAt ℝ (dslope (weight A) 0) 0 := by
  have h : AnalyticAt ℝ (weight A) 0 :=
    (exp_analytic _).comp (analyticAt_id.smul analyticAt_const)
  obtain ⟨p,hp⟩ := h
  exact hp.has_fpower_series_dslope_fslope.analyticAt.differentiableAt

omit [MeasurableSpace Ω] [BorelSpace Ω] in
theorem slope_zero (A : C(Ω,ℝ)) : dslope (weight A) 0 0 = A := by
  unfold weight
  rw [dslope_same,(hasDerivAt_exp_smul_const A (0:ℝ)).deriv]
  simp

variable (μ : Measure Ω) [IsProbabilityMeasure μ] (W B : C(Ω,ℝ)) (A : ι → C(Ω,ℝ))

def weighted (s : Finset ι) (t : ℝ) := weight B t * ∏ i ∈ s, weight (A i) t

def loopMean (s : Finset ι) (t : ℝ) :=
  avg μ (W * weighted B A s t) / avg μ (weighted B A s t)


theorem extract (s : Finset ι) (t : ℝ)
    (kill : ∀ u ⊂ s, avg μ (W * weighted B A u t) = 0) :
    avg μ (W * weighted B A s t) = t ^ s.card *
      avg μ (W * weight B t * ∏ i ∈ s, dslope (weight (A i)) 0 t) := by
  classical
  have e (i : ι) : t • dslope (weight (A i)) 0 t = weight (A i) t - 1 := by
    simpa [weight] using sub_smul_dslope (weight (A i)) 0 t
  rw [← smul_eq_mul (t^s.card),← map_smul,← mul_smul_comm,
    ← Finset.prod_const,← Finset.prod_smul]
  simp only [e,Finset.prod_sub,Finset.prod_const_one,mul_one,Finset.mul_sum,map_sum]
  rw [Finset.sum_eq_single ∅]
  · simp [weighted,mul_assoc]
  · intro u hu hne
    have hz := kill _ (Finset.sdiff_ssubset (Finset.mem_powerset.mp hu)
      (Finset.nonempty_iff_ne_empty.mpr hne))
    unfold weighted at hz
    rw [mul_left_comm]
    simp only [← mul_assoc] at hz
    rcases neg_one_pow_eq_or C(Ω,ℝ) u.card with h|h <;> simp [h,hz]
  · simp


/-- Before doing any single-link integrals the leading coefficient is
the Haar expectation with one trace insertion per column. The order of
the absolute error is one power higher than the area. -/
theorem remainder (s : Finset ι)
    (kill : ∀ t, ∀ u ⊂ s, avg μ (W * weighted B A u t) = 0) :
    (fun t => loopMean μ W B A s t - t^s.card * avg μ (W * ∏ i ∈ s, A i))
      =O[𝓝 (0:ℝ)] (fun t => t^(s.card+1)) := by
  let f := fun t => avg μ (W * weight B t * ∏ i ∈ s, dslope (weight (A i)) 0 t)
  let g := fun t => avg μ (weighted B A s t)
  have hw (C : C(Ω,ℝ)) : DifferentiableAt ℝ (weight C) 0 :=
    (hasDerivAt_exp_smul_const C 0).differentiableAt
  have hf : DifferentiableAt ℝ f 0 :=
    (avg μ).differentiableAt.comp 0
      ((differentiableAt_const W |>.mul (hw B)).mul
        (DifferentiableAt.fun_finsetProd fun i _ => slope_diff (A i)))
  have hg : DifferentiableAt ℝ g 0 :=
    (avg μ).differentiableAt.comp 0
      ((hw B).mul (DifferentiableAt.fun_finsetProd fun i _ => hw (A i)))
  have h₀ : g 0 = 1 := by simp [g,weighted,weight,avg_one]
  have h₁ : f 0 = avg μ (W * ∏ i ∈ s, A i) := by
    simp only [f,slope_zero]
    simp [weight]
  have hh := (isBigO_refl (fun t : ℝ => t^s.card) (𝓝 0)).mul
    (hf.div hg (by simp [h₀])).isBigO_sub
  simp only [Pi.div_apply,h₀,h₁,div_one,sub_zero,← pow_succ] at hh
  apply hh.congr_left
  intro t
  rw [loopMean,extract μ W B A s t (kill t),mul_sub,mul_div_assoc]


end
end FromAxioms.Wilson
