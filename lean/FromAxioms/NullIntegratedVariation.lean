import FromAxioms.NullBoostDensity
import FromAxioms.NullPhysicalGenerator

/-!
# The derivative of the measured pairing under the integral

Differentiate the full pairing under the two integrals on the
coherent core. The derivative is precisely the density used in the
right charge. A disk boundary has zero transverse measure.
-/
namespace FromAxioms.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule
open scoped ContDiff FourierTransform SchwartzMap

namespace Core
variable (v : Core) (ℏ : ℝ)

theorem response_integral {b : ℂ → ℝ} {T : ℝ} (h : Measurable b) (k : ∀ z, ‖b z‖ ≤ T) :
    Integrable (v.response ℏ b 0) ((volume : Measure ℝ).prod (volume : Measure ℂ)) ∧
    HasDerivAt (fun s => ∫ p : ℝ × ℂ, v.raw ℏ b s p) (∫ p, v.response ℏ b 0 p) 0 := by
  obtain ⟨g,i,u⟩ := v.response_bound ℏ b k
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=v.raw ℏ b)
    (F':=v.response ℏ b) (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
    (Eventually.of_forall fun s => (v.measurable_raw ℏ b h s).aestronglyMeasurable)
    (v.raw_integrable ℏ b h 0) (v.measurable_response ℏ b h 0).aestronglyMeasurable
    (ae_of_all _ fun p s hs => u p s hs) i (ae_of_all _ fun p s _ => v.response_deriv ℏ b s p)

def offset (z : ℂ) (A t : ℝ) : ℂ → ℝ := (Disk.disk z A).indicator (fun _ => t)

theorem offset_meas (z : ℂ) (A t : ℝ) : Measurable (offset z A t) :=
  measurable_const.indicator measurableSet_closedBall

theorem offset_bound (z : ℂ) (A t : ℝ) (y : ℂ) : ‖offset z A t y‖ ≤ ‖t‖ := by
  by_cases i : y ∈ Disk.disk z A <;> simp [offset,i]

variable (C : Cut) (m : ℝ) (z : ℂ) (A t : ℝ)

theorem raw_eq :
    ∀ᵐ y ∂(volume : Measure ℂ), ∀ u s,
      orbit (state C v) (Disk.region z A) ℏ m t y u s = v.raw ℏ (offset z A t) s (u,y) := by
  have a : ∀ᵐ y ∂(volume : Measure ℂ), y ∈ Disk.disk z A → y ∈ interior (Disk.disk z A) :=
    (ae_restrict_iff' measurableSet_closedBall).mp (ae_interior z A)
  filter_upwards [a] with y hy u s
  have e : ∀ᶠ n in atTop, ∀ p ∈ window y n,
      ((Disk.region z A).moveBy C t).height p = C.height p + offset z A t y := by
    by_cases d : y ∈ Disk.disk z A
    · rw [offset,indicator_of_mem d]
      exact inside C z A (hy d) t
    rw [offset,indicator_of_notMem d]
    exact outside C z A d t
  exact (orbit_eq _ m t _ (v.smooth C ℏ y) e u s).trans (v.first_eq C ℏ y u _)

theorem pairing_eq (s : ℝ) :
    pairing (state C v) ℏ m z A t s =
      (1/ℏ) * ∫ p : ℝ × ℂ, v.raw ℏ (offset z A t) s p := by
  rw [pairing,Measure.volume_eq_prod ℝ ℂ,
    integral_prod_symm _ (v.raw_integrable ℏ _ (offset_meas z A t) s)]
  refine congrArg (fun r : ℝ => 1/ℏ * r) ?_
  rw [← Disk.point_preserves.integral_comp measurableEquivRealProd.symm.measurableEmbedding]
  refine integral_congr_ae ?_
  filter_upwards [Disk.point_preserves.quasiMeasurePreserving.ae (v.raw_eq ℏ C m z A t)] with p hp
  exact integral_congr_ae (ae_of_all _ fun u => hp u s)

theorem response_eq :
    v.response ℏ (offset z A t) 0 =ᵐ[(volume : Measure ℝ).prod (volume : Measure ℂ)]
      fun p => generator (state C v) (Disk.region z A) ℏ m t p.1 p.2 := by
  filter_upwards [Measure.quasiMeasurePreserving_snd (μ:=volume) (ν:=volume) |>.ae
    (v.raw_eq ℏ C m z A t)] with p hp
  rw [generator,funext (hp p.1)]
  exact (v.response_deriv ℏ _ _ _).deriv.symm

theorem integrated :
    Integrable (fun p : ℝ × ℂ => generator (state C v) (Disk.region z A) ℏ m t p.1 p.2) ∧
    HasDerivAt (pairing (state C v) ℏ m z A t)
      ((1/ℏ) * ∫ p : ℝ × ℂ, generator (state C v) (Disk.region z A) ℏ m t p.1 p.2) 0 := by
  obtain ⟨i,j⟩ := v.response_integral ℏ (offset_meas z A t) (offset_bound z A t)
  refine ⟨i.congr (v.response_eq ℏ C m z A t),?_⟩
  rw [funext (v.pairing_eq ℏ C m z A t),Measure.volume_eq_prod ℝ ℂ,
    ← integral_congr_ae (v.response_eq ℏ C m z A t)]
  exact j.const_mul _

end Core

end
end FromAxioms.NullStress
