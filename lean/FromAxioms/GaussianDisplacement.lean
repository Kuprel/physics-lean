import FromAxioms.GaussianVertex

/-!
# Translation by a covariance vector

Establish the change of measure for a Gaussian law directly from all its
one-dimensional moment generating functions. The vector v paired with X
is characterized by Y(v) = Cov(X,Y). No inverse on the support is needed.
-/
namespace FromAxioms.GaussianDisplacement
open GaussianVertex ProbabilityTheory MeasureTheory Real
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsGaussian μ]
  (h : Centered μ) (X : StrongDual ℝ E)

omit [BorelSpace E] in
include h in
theorem moment (s : ℝ) : mgf X μ s = exp (Var[X; μ] * s^2/2) := by
  rw [mgf_gaussianReal (IsGaussian.map_eq_gaussianReal X),h X,zero_mul,zero_add,
    Real.coe_toNNReal _ (variance_nonneg X μ)]

omit [BorelSpace E] in
include h in
theorem integrable (s : ℝ) : Integrable (fun x => exp (s * X x)) μ := by
  by_contra bad
  have a := moment h X s
  rw [mgf,integral_undef bad] at a
  exact (exp_pos _).ne a

variable (v : E) (hv : ∀ Y : StrongDual ℝ E, Y v = cov[X,Y; μ])

include h hv in
private theorem test (s : ℝ) (Y : StrongDual ℝ E) :
    mgf Y (μ.map (fun x => x + s • v)) = mgf Y (μ.tilted (fun x => s * X x)) := by
  ext t
  have l : mgf Y (μ.map (fun x => x + s • v)) t = mgf Y μ t * exp (t * s * Y v) := by
    rw [mgf_map (by fun_prop) (by fun_prop),mgf,mgf,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with x
    rw [Function.comp_apply,map_add,map_smul,smul_eq_mul,← exp_add]
    ring_nf
  let Z : StrongDual ℝ E := s • X + t • Y
  have r : mgf Y (μ.tilted (fun x => s * X x)) t = mgf Z μ 1 / mgf X μ s := by
    conv_rhs => lhs; unfold mgf
    rw [mgf,integral_tilted_mul_eq_mgf (X := ⇑X),← integral_div]
    apply integral_congr_ae
    filter_upwards with x
    change exp (s * X x) / mgf X μ s * exp (t * Y x) =
      exp (1 * (s * X x + t * Y x)) / mgf X μ s
    rw [one_mul,exp_add,div_mul_eq_mul_div]
  have e : Var[Z; μ] = s^2 * Var[X; μ] + 2*(s*(t*cov[X,Y; μ])) + t^2 * Var[Y; μ] := by
    change Var[s • ⇑X + t • ⇑Y; μ] = _
    rw [variance_add ((IsGaussian.memLp_dual μ X 2 (by simp)).const_smul s)
      ((IsGaussian.memLp_dual μ Y 2 (by simp)).const_smul t),
      variance_smul,variance_smul,covariance_smul_left,covariance_smul_right]
  rw [l,r,hv,moment h,moment h,moment h,e,← exp_add,← exp_sub]
  ring_nf

variable [SecondCountableTopology E] [CompleteSpace E]

include h hv in
theorem translate (s : ℝ) :
    μ.map (fun x => x + s • v) = μ.tilted (fun x => s * X x) := by
  have : IsProbabilityMeasure (μ.tilted (fun x => s * X x)) :=
    isProbabilityMeasure_tilted (integrable h X s)
  have : IsProbabilityMeasure (μ.map (fun x => x + s • v)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  apply Measure.ext_of_charFunDual
  ext1 Y
  have all : integrableExpSet (⇑Y) (μ.map (fun x => x + s • v)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    change Integrable (fun x => exp (t * Y x)) _
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa only [Function.comp_def,map_add,map_smul,smul_eq_mul,mul_add,exp_add] using
      (integrable h Y t).mul_const (exp (t * (s * Y v)))
  have p := eqOn_complexMGF_of_mgf (test h X v hv s Y) (show Complex.I ∈
      {z : ℂ | z.re ∈ interior (integrableExpSet (⇑Y) (μ.map (fun x => x + s • v)))} by simp [all])
  simpa [charFunDual,BoundedContinuousFunction.probCharDual_apply,complexMGF,mul_comm] using p

include h hv in
theorem identity (F : E → ℝ) (hc : Continuous F) (s : ℝ) :
    (∫ x, exp (s * X x) * F x ∂μ) =
      exp (Var[X; μ] * s^2/2) * ∫ x, F (x + s • v) ∂μ := by
  rw [← integral_map (by fun_prop) hc.aestronglyMeasurable,
    translate h X v hv s,integral_tilted_mul_eq_mgf (X := ⇑X),moment h,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul,← mul_assoc,mul_div_cancel₀ _ (exp_pos _).ne']

open Set Filter Topology

private theorem boost (s x : ℝ) (hs : s ∈ Ioo (-1:ℝ) 1) :
    exp (s*x) * |x| ≤ exp (2*x) + exp (-2*x) := by
  have p : |x| ≤ exp |x| := by linarith only [Real.add_one_le_exp |x|]
  refine (mul_le_mul_of_nonneg_left p (exp_pos (s*x)).le).trans ?_
  rw [← exp_add]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact le_add_of_le_of_nonneg (exp_le_exp.mpr
      (by nlinarith only [mul_le_mul_of_nonneg_right hs.2.le hx])) (exp_pos _).le
  · rw [abs_of_nonpos hx]
    exact le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr
      (by nlinarith only [mul_le_mul_of_nonpos_right hs.1.le hx]))

omit [SecondCountableTopology E] [CompleteSpace E] in
include h in
theorem mark {F : E → ℝ} (hc : Continuous F) (hi : MemLp F 2 μ) :
    HasDerivAt (fun s => ∫ x, exp (s * X x) * F x ∂μ) (∫ x, X x * F x ∂μ) 0 := by
  have exp2 (s : ℝ) : MemLp (fun x => exp (s * X x)) 2 μ := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
    simpa only [sq,← Real.exp_add,← two_mul,← mul_assoc] using
      (show Integrable (fun x => exp (2*s*X x)) μ from integrable h X (2*s))
  let g (x : E) := (exp (2*X x) + exp (-2*X x)) * ‖F x‖
  have ig : Integrable g μ := ((exp2 2).add (exp2 (-2))).integrable_mul hi.norm
  let A (s : ℝ) (x : E) := exp (s * X x) * F x
  let D (s : ℝ) (x : E) := exp (s * X x) * X x * F x
  have bound : ∀ᵐ x ∂μ, ∀ s ∈ Ioo (-1:ℝ) 1, ‖D s x‖ ≤ g x := by
    filter_upwards with x s hs
    unfold D g
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (exp_pos _).le,Real.norm_eq_abs (X x)]
    exact mul_le_mul_of_nonneg_right (boost _ _ hs) (norm_nonneg _)
  have d := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := A) (F' := D)
    (Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one)
    (Eventually.of_forall fun _ => by unfold A; fun_prop)
    (by simpa [A] using hi.integrable (by norm_num))
    (by unfold D; fun_prop) bound ig (Eventually.of_forall fun x s _ => by
      simpa [D,A] using (((hasDerivAt_id' s).mul_const (X x)).exp.mul_const (F x)))
  simpa [A,D] using d.2

include h hv in
/-- Integration by parts for a possibly degenerate centered Gaussian law. -/
theorem parts {F G : E → ℝ} (hc : Continuous F) (hi : MemLp F 2 μ)
    (gc : Continuous G)
    (d : ∀ x : E, ∀ s : ℝ, HasDerivAt (fun t => F (x + t • v)) (G (x + s • v)) s)
    {b : E → ℝ} (ib : Integrable b μ)
    (bound : ∀ x (s : ℝ), |s| ≤ 1 → |G (x + s • v)| ≤ b x) :
    (∫ x, X x * F x ∂μ) = ∫ x, G x ∂μ := by
  have a := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun (s : ℝ) x => F (x + s • v)) (F' := fun (s : ℝ) x => G (x + s • v))
    (Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one)
    (Eventually.of_forall fun _ => by fun_prop) (by simpa using hi.integrable (by norm_num))
    (by fun_prop) (Eventually.of_forall fun x s hs => by
      rw [Real.norm_eq_abs]; exact bound _ _ (abs_le.mpr ⟨hs.1.le,hs.2.le⟩))
    ib (Eventually.of_forall fun x s _ => d x s)
  have l := mark h X hc hi
  rw [show (fun s => ∫ x, exp (s*X x)*F x ∂μ) = _ from funext (identity h X v hv F hc)] at l
  have e := ((((hasDerivAt_id' (0:ℝ)).pow 2).const_mul Var[X; μ]).div_const 2).exp
  simpa using l.unique (e.fun_mul a.2)

end
end FromAxioms.GaussianDisplacement
