import FromAxioms.NullLineGenerator

/-!
# Differentiating the one-particle boost on the scalar core

The rapidity of the integration variable stays in a fixed compact set.
For a patch displacement the extra phase has just two possible values
on the transverse plane, even for a merely measurable initial cut.
-/
namespace FromAxioms.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule

open scoped ContDiff FourierTransform SchwartzMap

namespace Mode

variable (v w : Mode)

theorem amplitude_smooth : ContDiff ℝ ∞ v.amplitude :=
  v.value_smooth.comp (show ContDiff ℝ ∞ momentum by unfold momentum; fun_prop)

def kernel (b : ℝ) (p : ℝ × ℝ) :=
  conj (v.amplitude (π*p.1+p.2)) * LightFront.unit (phase b p.1 p.2) * w.amplitude p.2

theorem kernel_smooth (b : ℝ) : ContDiff ℝ ∞ (v.kernel w b) := by
  have j : ContDiff ℝ ∞ (conj : ℂ → ℂ) := conjCLE.contDiff
  have d := v.amplitude_smooth
  have e := w.amplitude_smooth
  have u : ContDiff ℝ ∞ LightFront.unit := by
    have e : ContDiff ℝ ∞ (fun r : ℝ => (r:ℂ) * I) := ofRealCLM.contDiff.mul contDiff_const
    exact e.cexp
  unfold kernel phase momentum
  fun_prop

theorem matrix_diff (b : ℝ) : DifferentiableAt ℝ (v.matrix w b) 0 := by
  let F (s r : ℝ) := v.kernel w b (s,r)
  let G (s r : ℝ) := fderiv ℝ (v.kernel w b) (s,r) (1,0)
  let K := tsupport w.amplitude
  have k : IsCompact K := w.compact_rapidity
  have h := v.kernel_smooth w b
  have c (s : ℝ) : Continuous (F s) := h.continuous.comp (continuous_const.prodMk continuous_id)
  have d : Continuous (fun p : ℝ × ℝ => G p.1 p.2) :=
    (h.continuous_fderiv (by simp)).clm_apply continuous_const
  have a (s r : ℝ) : HasDerivAt (fun t => F t r) (G s r) s := by
    have j : HasDerivAt (fun t : ℝ => (t,r)) ((1,0) : ℝ × ℝ) s :=
      (hasDerivAt_id' s).prodMk (hasDerivAt_const s r)
    exact (h.differentiable (by simp) (s,r)).hasFDerivAt.comp_hasDerivAt
      (f:=fun t : ℝ => (t,r)) s j
  have e : v.matrix w b = fun s => ∫ r in K, F s r := by
    funext s
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro r hr
    simp [F,kernel,show w.amplitude r = 0 from image_eq_zero_of_notMem_tsupport hr]
  rw [e]
  obtain ⟨M,hM⟩ := ((isCompact_Icc (a:=(-1:ℝ)) (b:=1)).prod k).exists_bound_of_continuousOn
    d.continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume.restrict K) (F:=F) (F':=G) (bound:=fun _ => M)
    (Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) (by norm_num : (0:ℝ) < 1))
    (Eventually.of_forall fun t => (c t).aestronglyMeasurable)
    ((c 0).continuousOn.integrableOn_compact k)
    (d.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    ((ae_restrict_mem k.measurableSet).mono fun r hr t ht => hM (t,r) ⟨ht,hr⟩)
    (integrableOn_const k.measure_lt_top.ne) (.of_forall fun r s _ => a s r)).2.differentiableAt

theorem matrix_times (a c : ℂ) (b s : ℝ) :
    (v.times a).matrix (w.times c) b s = conj a * c * v.matrix w b s := by
  rw [matrix,matrix,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  dsimp only
  rw [amplitude_times,amplitude_times,map_mul]
  ring

end Mode

namespace Core

variable (C : Cut) (B : Region) (t : ℝ)

theorem simple_diff (v w : Mode) (g k : Sheet) :
    DifferentiableAt ℝ ((simple v g).coefficient (simple w k) C (B.moveBy C t)) 0 := by
  let L (R : Set Plane) := ∫ p in R, conj (g p) * k p
  have e : (simple v g).coefficient (simple w k) C (B.moveBy C t) = fun s =>
      L B.carrier * v.matrix w t s + L B.carrierᶜ * v.matrix w 0 s := by
    funext s
    obtain ⟨i,j⟩ := (simple v g).integrate (simple w k) C (B.moveBy C t) s
    rw [← j,← integral_add_compl B.measurable i]
    unfold L
    rw [← integral_mul_const,← integral_mul_const]
    congr 1
    · refine setIntegral_congr_fun B.measurable fun p hp => ?_
      simp only [elements,simple,Mode.matrix_times,residue,B.height,indicator_of_mem hp,
        add_sub_cancel_left]
    · refine setIntegral_congr_fun B.measurable.compl fun p hp => ?_
      simp only [elements,simple,Mode.matrix_times,residue,B.height,
        indicator_of_notMem (show p ∉ B.carrier from hp),add_zero,sub_self]
  rw [e]
  exact ((v.matrix_diff w t).const_mul _).add ((v.matrix_diff w 0).const_mul _)

def amplitudeAt (v w : One) (s : ℝ) :=
  ⟪C.T v,(B.moveBy C t).boostAt s (C.T w)⟫_ℂ

theorem packet_diff {x y : One} (a : x ∈ packets) (b : y ∈ packets) :
    DifferentiableAt ℝ (amplitudeAt C B t x y) 0 := by
  unfold amplitudeAt
  unfold packets at a b
  induction a using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨v,g⟩,rfl⟩ := hx
    induction b using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨w,k⟩,rfl⟩ := hy
      exact simple_diff C B t v w g k
    | zero => simp
    | add _ _ _ _ i j => simpa only [map_add,inner_add_right] using! i.add j
    | smul c _ _ i => simpa only [map_smul,inner_smul_right] using i.const_mul c
  | zero => simp
  | add _ _ _ _ i j => simpa only [map_add,inner_add_left] using! i.add j
  | smul c _ _ i => simpa only [map_smul,inner_smul_left] using i.const_mul (conj c)

theorem coefficient_diff (v w : Core) :
    DifferentiableAt ℝ (v.coefficient w C (B.moveBy C t)) 0 :=
  packet_diff C B t v.finite w.finite

end Core

end
end FromAxioms.NullStress
