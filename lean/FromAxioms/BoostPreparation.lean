import FromAxioms.PairedTranslation
import FromAxioms.SmoothCutReduction
import FromAxioms.TransportEntropy
import FromAxioms.Stone

/-!
# A second smoothing at the early cut

Average a bounded preparation under the boost based at the early cut.
The average has a boost derivative. A linear bound on its translation
increments is inherited from the first smoothing because the boost
only rescales the translation parameter.
-/
namespace FromAxioms.RelativeGraph
noncomputable section
open DoubleCommutant CutEntropy Set Submodule Filter Topology MeasureTheory
open scoped InnerProductSpace ClosedSubmodule ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a x u v : H} {N : VonNeumannAlgebra H} {A : Motion H}

open Stone

def shiftFlow (A : Motion H) (c : ∀ x, Continuous (fun t => A.Z t x)) : Flow H :=
  ⟨A.Z,A.origin,fun s t x => (A.group s t x).symm,c⟩

omit [CompleteSpace H] in
theorem linear_of_smooth (c : ∀ x, Continuous (fun t => A.Z t x))
    (d : Differentiable ℝ (fun t => A.Z t x)) : LinearOrbit A.Z x := by
  let F := shiftFlow A c
  let v := deriv (fun t => A.Z t x) 0
  have h (t) : HasDerivAt (fun r => A.Z r x) (A.Z t v) t :=
    by simpa only [add_zero] using! Stone.translate F (d 0).hasDerivAt t
  refine ⟨‖v‖,norm_nonneg _,fun t ht => ?_⟩
  simpa only [A.origin,sub_zero] using
    norm_image_sub_le_of_norm_deriv_le_segment' (a:=0) (b:=t)
      (fun s _ => (h s).hasDerivWithinAt) (fun s _ => (A.Z s).norm_map v |>.le)
      t ⟨ht,le_rfl⟩

omit [CompleteSpace H] in
theorem linear_smul {Z : ℝ → UnitaryOp H} (b : LinearOrbit Z x) (q : ℝ) :
    LinearOrbit Z (q • x) := by
  obtain ⟨C,hC,h⟩ := b
  refine ⟨‖q‖*C,mul_nonneg (norm_nonneg _) hC,fun t ht => ?_⟩
  rw [← Complex.coe_smul,map_smul,← smul_sub,norm_smul,Complex.norm_real,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h _ ht) (norm_nonneg _)

omit [CompleteSpace H] in
theorem boost_linear (b : LinearOrbit A.Z x) (s : ℝ) :
    LinearOrbit A.Z (A.M s x) := by
  obtain ⟨C,hC,h⟩ := b
  have p : 0 ≤ scale s := (Real.exp_pos _).le
  refine ⟨C*scale s,mul_nonneg hC p,fun t ht => ?_⟩
  rw [A.affine,← map_sub,LinearIsometryEquiv.norm_map,mul_assoc]
  exact h _ (mul_nonneg p ht)

variable (F : Flow H)

def average (x : H) (ε : ℝ) := ε⁻¹ • ∫ s in -ε..0, F.U s x

theorem average_limit (x : H) : Tendsto (average F x) (𝓝[>] 0) (𝓝 x) := by
  have e := intervalIntegral.integral_hasDerivAt_left
    ((F.strong x).intervalIntegrable (μ:=volume) 0 0)
    ((F.strong x).stronglyMeasurableAtFilter _ _) (F.strong x).continuousAt
  have d := (e.scomp_of_eq 0 (hasDerivAt_id' (0:ℝ)).neg (neg_zero.symm)).tendsto_slope_zero_right
  simpa [Function.comp_def,F.zero,average] using! d

theorem average_diff (x : H) (ε : ℝ) :
    DifferentiableAt ℝ (fun s => F.U s (average F x ε)) 0 := by
  rw [average,intervalIntegral.integral_symm]
  simp only [← Complex.coe_smul (ε⁻¹),map_smul,map_neg]
  exact ((primitive_deriv F x (-ε)).differentiableAt.neg).const_smul _

theorem average_linear {l ε : ℝ} (he : 0 < ε) (f : ∀ s, F.U s = A.about l s)
    (b : LinearOrbit A.Z x) : LinearOrbit A.Z (average F x ε) := by
  obtain ⟨C,hC,h⟩ := b
  apply linear_smul
  refine ⟨C*ε,mul_nonneg hC he.le,fun t ht => ?_⟩
  let L := (A.Z t).toContinuousLinearEquiv.toContinuousLinearMap
  have e := L.intervalIntegral_comp_comm ((F.strong x).intervalIntegrable (μ:=volume) (-ε) 0)
  rw [← show _ = A.Z t (∫ s in -ε..0, F.U s x) from e,
    ← intervalIntegral.integral_sub (f:=fun s => L (F.U s x)) ((L.continuous.comp (F.strong x)).intervalIntegrable _ _)
      ((F.strong x).intervalIntegrable _ _)]
  have d (s : ℝ) (hs : s ∈ uIoc (-ε) 0) : ‖L (F.U s x) - F.U s x‖ ≤ C*t := by
    rw [uIoc_of_le (neg_nonpos.mpr he.le)] at hs
    have hp : 0 ≤ scale s := (Real.exp_pos _).le
    have hq : scale s ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hs.2)
    change ‖A.Z t (F.U s x) - F.U s x‖ ≤ C*t
    rw [f,Motion.factor,A.affine,A.group,add_comm (scale s*t),← A.group,← map_sub,
      LinearIsometryEquiv.norm_map,← map_sub,LinearIsometryEquiv.norm_map]
    exact (h _ (mul_nonneg hp ht)).trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left ht hq) hC)
  have g := intervalIntegral.norm_integral_le_of_norm_le_const d
  rw [sub_neg_eq_add,zero_add,abs_of_pos he,mul_right_comm] at g
  exact g

theorem average_prepared (fix : ∀ s, F.U s a = a)
    (pres : ∀ s, carries (F.U s) N N) (T : N.toStarSubalgebra)
    {ε : ℝ} (he : 0 < ε) :
    ∃ B : N.toStarSubalgebra, ‖B.val‖ ≤ ‖T.val‖ ∧ average F (T.val a) ε = B.val a := by
  let D := fun s => (F.U s).conjStarAlgEquiv T.val
  have app (s : ℝ) (y : H) : D s y = F.U s (T.val (F.U (-s) y)) := by
    have e : (F.U s).symm y = F.U (-s) y := by
      rw [LinearIsometryEquiv.symm_apply_eq,← F.add,add_neg_cancel,F.zero]
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,e]
  have c (y : H) : Continuous (fun s => D s y) := by
    let f := fun s => T.val (F.U (-s) y)
    have h : Continuous f := T.val.continuous.comp ((F.strong y).comp continuous_neg)
    simp_rw [app]
    apply continuous_iff_continuousAt.mpr
    intro s
    have b := (tendsto_iff_dist_tendsto_zero.mp (h.tendsto s)).add
      (tendsto_iff_dist_tendsto_zero.mp ((F.strong (f s)).tendsto s))
    rw [add_zero] at b
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun t => ?_) b
    have d := dist_triangle (F.U t (f t)) (F.U t (f s)) (F.U s (f s))
    rw [(F.U t).isometry.dist_eq] at d
    exact d
  obtain ⟨B,hb,w⟩ := past_operator N D c (fun s _ => pres s _ T.property)
    (norm_nonneg T.val) (fun s y => by
      rw [app,LinearIsometryEquiv.norm_map]
      simpa only [LinearIsometryEquiv.norm_map] using T.val.le_opNorm (F.U (-s) y)) he
  refine ⟨B,hb,?_⟩
  simp only [w,average,app,fix]

end
end FromAxioms.RelativeGraph
