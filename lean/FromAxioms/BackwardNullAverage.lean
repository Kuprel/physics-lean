import FromAxioms.CutBalance

/-!
# Smoothing the translation orbit into the past

Backward averages approach the initial vector and have differentiable
translation orbits. The scalar first moment used in the entropy sum
rule then follows at the normalized average. No energy bound on the
initial vector enters.
-/
namespace FromAxioms.CutEntropy.Motion
open Filter Topology MeasureTheory Set
open scoped ComplexInnerProductSpace
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : Motion H) (cont : ∀ x, Continuous (fun s => A.Z s x))

def past (x : H) (ε : ℝ) := ε⁻¹ • ∫ s in -ε..0, A.Z s x

include cont in
theorem past_limit (x : H) : Tendsto (A.past x) (𝓝[>] 0) (𝓝 x) := by
  have e := intervalIntegral.integral_hasDerivAt_left
    ((cont x).intervalIntegrable (μ:=volume) 0 0)
    ((cont x).stronglyMeasurableAtFilter _ _) (cont x).continuousAt
  have d := (e.scomp_of_eq 0 (hasDerivAt_id' (0:ℝ)).neg (neg_zero.symm)).tendsto_slope_zero_right
  simpa [Function.comp_def,A.origin,past] using! d

include cont in
theorem past_translate (x : H) (ε t : ℝ) :
    A.Z t (A.past x ε) = ε⁻¹ •
      ((∫ s in (0:ℝ)..t, A.Z s x) - ∫ s in (0:ℝ)..t + -ε, A.Z s x) := by
  let T := (A.Z t).toContinuousLinearEquiv.toContinuousLinearMap
  let f := fun s => A.Z s x
  have e : (∫ s in -ε..0, T (f s)) = A.Z t (∫ s in -ε..0, f s) :=
    T.intervalIntegral_comp_comm ((cont x).intervalIntegrable _ _)
  rw [past,← Complex.coe_smul,map_smul,Complex.coe_smul,← e,
    intervalIntegral.integral_interval_sub_left ((cont x).intervalIntegrable _ _)
      ((cont x).intervalIntegrable _ _)]
  change ε⁻¹ • (∫ s in -ε..0, A.Z t (A.Z s x)) = _
  simp_rw [A.group]
  rw [intervalIntegral.integral_comp_add_left f,add_zero]

include cont in
theorem smooth_past (x : H) (ε : ℝ) :
    Differentiable ℝ (fun t => A.Z t (A.past x ε)) := by
  let F := fun t => ∫ s in (0:ℝ)..t, A.Z s x
  have d : Differentiable ℝ F := fun t =>
    (intervalIntegral.integral_hasDerivAt_right ((cont x).intervalIntegrable 0 t)
      ((cont x).stronglyMeasurableAtFilter _ _) (cont x).continuousAt).differentiableAt
  simp_rw [A.past_translate cont]
  exact (d.sub (d.comp (differentiable_id.add (differentiable_const (-ε))))).const_smul _

omit [CompleteSpace H] in
theorem energy_of_smooth {x : H} (d : DifferentiableAt ℝ (fun t => A.Z t x) 0) :
    ∃ E, Energy A.Z x E := by
  have e : DifferentiableAt ℝ (fun t => amp (A.Z t) x) 0 :=
    DifferentiableAt.inner ℂ (differentiableAt_const _) d
  have r := (Complex.reCLM.differentiableAt.comp _ e).hasDerivAt
  have i := (Complex.imCLM.differentiableAt.comp _ e).hasDerivAt
  have peak : IsLocalMax (fun t => (amp (A.Z t) x).re) 0 := by
    apply Eventually.of_forall
    intro t
    change (amp (A.Z t) x).re ≤ (amp (A.Z 0) x).re
    rw [amp,amp,A.origin,inner_self_eq_norm_sq_to_K]
    simpa [pow_two] using (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜:=ℂ) x (A.Z t x))
  rw [peak.hasDerivAt_eq_zero r] at r
  exact ⟨_,r,i⟩
end
end FromAxioms.CutEntropy.Motion
