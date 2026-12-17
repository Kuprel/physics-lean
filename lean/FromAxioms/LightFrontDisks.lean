import FromAxioms.LightFrontAlgebra
import FromAxioms.ShrinkingPatch

/-!
# Round transverse patches of specified area

Use the isometric Euclidean coordinates on the transverse plane for
differentiation. The identification with the product coordinates in
the Fourier integral preserves Lebesgue measure. The closed disks
belong to the same Vitali family at each center.
-/
namespace FromAxioms.LightFront
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open WedgeWave WedgeTest WedgeCorrelation LightFrontShell ModularStrip

open Metric CutEntropy

namespace Disk

def point (p : Plane) : ℂ := measurableEquivRealProd.symm p

theorem point_cont : Continuous point := equivRealProdCLM.symm.continuous

theorem point_preserves : MeasurePreserving point volume volume :=
  volume_preserving_equiv_real_prod.symm _

@[simp] theorem to_point (z : ℂ) : point (z.re,z.im) = z := rfl

def radius (A : ℝ) : ℝ := if 0 < A then Real.sqrt (A/π) else 1

theorem positive (A : ℝ) : 0 < radius A := by
  unfold radius
  split <;> positivity

def disk (z : ℂ) (A : ℝ) := closedBall z (radius A)

def region (z : ℂ) (A : ℝ) : Region where
  carrier := point ⁻¹' disk z A
  measurable := point_cont.measurable measurableSet_closedBall
  inside := by
    refine ⟨(z.re,z.im),mem_interior_iff_mem_nhds.mpr ?_⟩
    have h : disk z A ∈ 𝓝 (point (z.re,z.im)) := closedBall_mem_nhds z (positive A)
    exact point_cont.continuousAt.preimage_mem_nhds h
  outside := by
    let w := z + ((radius A + 1 : ℝ) : ℂ)
    have h : w ∉ disk z A := by
      rw [disk,mem_closedBall,dist_eq_norm,show w - z = _ from add_sub_cancel_left _ _,
        norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [positive A])]
      linarith
    have o : IsOpen (point ⁻¹' disk z A)ᶜ :=
      (isClosed_closedBall.preimage point_cont).isOpen_compl
    rw [o.interior_eq]
    exact ⟨(w.re,w.im),h⟩

theorem membership (z : ℂ) (A : ℝ) (p : Plane) :
    p ∈ (region z A).carrier ↔ dist (point p) z ≤ radius A := Iff.rfl

theorem area {A : ℝ} (h : 0 < A) (z : ℂ) : volume.real (disk z A) = A := by
  rw [Measure.real,disk,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (positive A).le,ENNReal.coe_toReal,NNReal.coe_real_pi,
    radius,if_pos h,Real.sq_sqrt (by positivity),div_mul_cancel₀ _ Real.pi_ne_zero]

theorem radius_limit : Tendsto radius (𝓝[>] 0) (𝓝 0) := by
  have a : Continuous (fun t : ℝ => Real.sqrt (t/π)) := by fun_prop
  have h := (a.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  simp only [zero_div,Real.sqrt_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (if_pos (show 0 < t from ht)).symm

theorem patches (z : ℂ) : Patches volume z (disk z) where
  finite := Eventually.of_forall fun _ => measure_closedBall_lt_top
  area := by
    filter_upwards [self_mem_nhdsWithin] with A hA
    exact area hA z
  shrink V hV := by
    obtain ⟨r,hr,e⟩ := Metric.mem_nhds_iff.mp hV
    filter_upwards [radius_limit.eventually (gt_mem_nhds hr)] with A hA
    exact (closedBall_subset_ball hA).trans e

def family : VitaliFamily (volume : Measure ℂ) :=
  IsUnifLocDoublingMeasure.vitaliFamily volume 0

theorem vitali (z : ℂ) (A : ℝ) : disk z A ∈ family.setsAt z :=
  IsUnifLocDoublingMeasure.closedBall_mem_vitaliFamily_of_dist_le_mul volume
    (by simp : dist z z ≤ 0 * radius A) (positive A)

theorem moved (C : Cut) (z : ℂ) (A t : ℝ) (p : Plane) :
    ((region z A).moveBy C t).height p =
      C.height p + (disk z A).indicator (fun _ => t) (point p) := by
  rw [Region.height]
  by_cases h : point p ∈ disk z A
  · rw [indicator_of_mem h,indicator_of_mem (show p ∈ (region z A).carrier from h)]
  rw [indicator_of_notMem h,indicator_of_notMem (show p ∉ (region z A).carrier from h)]

end Disk

end
end FromAxioms.LightFront
