import Mathlib
import math.Irreducible

/-!
# Local and nonlocal terms on shrinking patches

Take patches of area A shrinking to x. Continuous densities converge
under averaging. A double integral with a kernel dominated by an
integrable function of separation is o(A), even for an unbounded
majorant. Uniformity in the translation follows from absolute
continuity of the integral.
-/
namespace Theory.CutEntropy
open Filter Set Topology MeasureTheory Metric
noncomputable section

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {m : Measure X} {x : X} {P : ℝ → Set X}

structure Patches (m : Measure X) (x : X) (P : ℝ → Set X) : Prop where
  finite : ∀ᶠ A in 𝓝[>] (0:ℝ), m (P A) < ⊤
  area : ∀ᶠ A in 𝓝[>] (0:ℝ), m.real (P A) = A
  shrink : ∀ U ∈ 𝓝 x, ∀ᶠ A in 𝓝[>] (0:ℝ), P A ⊆ U

namespace Patches
variable (B : Patches m x P)
include B

theorem small : Tendsto (m ∘ P) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id.tendsto
  have e := ENNReal.tendsto_ofReal h
  rw [ENNReal.ofReal_zero] at e
  refine e.congr' ?_
  filter_upwards [B.finite,B.area] with A hf ha
  exact (congrArg ENNReal.ofReal ha.symm).trans (ENNReal.ofReal_toReal hf.ne)

theorem mean {f : X → ℝ} (hc : ContinuousAt f x)
    (hi : ∀ᶠ A in 𝓝[>] (0:ℝ), IntegrableOn f (P A) m) :
    Tendsto (fun A => (∫ y in P A, f y ∂m)/A) (𝓝[>] 0) (𝓝 (f x)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have h := B.shrink _ (hc.preimage_mem_nhds (ball_mem_nhds _ (half_pos he)))
  filter_upwards [B.finite,B.area,hi,h,self_mem_nhdsWithin] with A hf ha hfi hU hA
  have hp : 0 < A := hA
  have e := norm_setIntegral_le_of_norm_le_const (μ:=m) (f:=fun y => f y - f x)
    (C:=ε/2) hf (fun y hy => by
      rw [← dist_eq_norm]
      exact (mem_ball.mp (hU hy)).le)
  rw [integral_sub hfi (integrableOn_const hf.ne),setIntegral_const,smul_eq_mul,ha] at e
  rw [dist_eq_norm,div_sub' hp.ne',norm_div,Real.norm_of_nonneg hp.le,div_lt_iff₀ hp]
  exact e.trans_lt (mul_lt_mul_of_pos_right (half_lt_self he) hp)
end Patches

section Shift
variable {Y : Type*} [AddGroup Y] [MeasurableSpace Y] [MeasurableAdd Y]
    {ν : Measure Y} [ν.IsAddRightInvariant] {Q : ℝ → Set Y}

theorem uniform {g : Y → ℝ} (hg : Integrable g ν)
    (h : Tendsto (ν ∘ Q) (𝓝[>] 0) (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ A in 𝓝[>] (0:ℝ), ∀ z, (∫ y in Q A, g (y-z) ∂ν) < ε := by
  let S := fun p : ℝ × Y => (fun y => y-p.2) '' Q p.1
  have hs : Tendsto (ν ∘ S) ((𝓝[>] 0) ×ˢ (⊤ : Filter Y)) (𝓝 0) := by
    refine (h.comp tendsto_fst).congr fun p => ?_
    have e := (measurePreserving_sub_right ν p.2).measure_preimage_emb
      (MeasurableEquiv.subRight p.2).measurableEmbedding (S p)
    rw [show (fun y => y-p.2) ⁻¹' S p = Q p.1 from
      preimage_image_eq _ (MeasurableEquiv.subRight p.2).injective] at e
    exact e
  have e := ((hg.tendsto_setIntegral_nhds_zero hs).eventually (gt_mem_nhds he)).curry
  filter_upwards [e] with A hA z
  rw [← (measurePreserving_sub_right ν z).setIntegral_image_emb
    (MeasurableEquiv.subRight z).measurableEmbedding]
  exact (eventually_top.mp hA) z

theorem off_diagonal {K : Y → Y → ℝ} {g : Y → ℝ} (hg : Integrable g ν)
    (dom : ∀ z y, ‖K z y‖ ≤ g (y-z))
    (h : Tendsto (ν ∘ Q) (𝓝[>] 0) (𝓝 0))
    (finite : ∀ᶠ A in 𝓝[>] (0:ℝ), ν (Q A) < ⊤)
    (area : ∀ᶠ A in 𝓝[>] (0:ℝ), ν.real (Q A) = A) :
    Tendsto (fun A => (∫ z in Q A, ∫ y in Q A, K z y ∂ν ∂ν)/A) (𝓝[>] 0) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [uniform hg h (half_pos he),finite,area,self_mem_nhdsWithin]
    with A hu hf ha hA
  have hp : 0 < A := hA
  rw [dist_zero_right,norm_div,Real.norm_of_nonneg hp.le,div_lt_iff₀ hp]
  have b (z) (_ : z ∈ Q A) : ‖∫ y in Q A, K z y ∂ν‖ ≤ ε/2 :=
    (norm_integral_le_of_norm_le
      ((measurePreserving_sub_right ν z).integrable_comp_of_integrable hg).integrableOn
      (ae_of_all _ (dom z))).trans (hu z).le
  have e := norm_setIntegral_le_of_norm_le_const (μ:=ν) hf b
  rw [ha] at e
  exact e.trans_lt (mul_lt_mul_of_pos_right (half_lt_self he) hp)
end Shift
end
end Theory.CutEntropy
