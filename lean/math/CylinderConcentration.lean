import math.CylinderProjection
import math.PacketConcentration

/-!
# Smooth angular localization on the cylinder

The same normalized angular measure used to project the modes gives
positive mass to every nonempty open set and allows every positive
measurable set to be subdivided. The weights are restrictions of
smooth functions on the ambient quaternion space.
-/
namespace Theory.Cylinder.LocalSource
noncomputable section
set_option autoImplicit false
open MeasureTheory EuclideanWord.SU2Haar PacketLocalization Set Filter Topology
open scoped Quaternion ContDiff

theorem angular_haar : haarS.IsHaarMeasure :=
  Measure.isHaarMeasure_of_isCompact_nonempty_interior haarS univ isCompact_univ
    (by simp) (by simp) (measure_ne_top _ _)

attribute [local instance] angular_haar

theorem angular_null : NullSingletonClass haarS := by
  have inf : (univ : Set Sphere).Infinite := by
    intro f
    apply Icc_infinite (zero_lt_one' ℝ)
    refine (f.image (fun y : Sphere => (y:ℍ).re)).subset ?_
    intro x hx
    refine ⟨tor (Real.arccos x),mem_univ _,?_⟩
    exact Real.cos_arccos (by linarith [hx.1]) hx.2
  by_cases h : haarS {(1:Sphere)} = 0
  · exact ⟨fun y => (Measure.haar_singleton haarS y).trans h⟩
  exact False.elim ((measure_ne_top haarS univ)
    (inf.meas_eq_top ⟨_,h,fun y _ => (Measure.haar_singleton haarS y).ge⟩))

attribute [local instance] angular_null

theorem angular_split {s : Set Sphere} (m : MeasurableSet s) (p : 0 < haarS s) :
    ∃ t ⊆ s, MeasurableSet t ∧ 0 < haarS t ∧ haarS t < haarS s :=
  subdivide m p

def angular (a : Sphere) := normalized haarS a

theorem angular_concentration (a : Sphere) :
    Tendsto (fun n => ∫ y, (angular a).val n y ^ 2 ∂haarS) atTop atTop :=
  (angular a).concentrates

def ambient (a : Sphere) (n : ℕ) (y : ℍ) :=
  expNegInvGlue (radius n ^ 2 - ‖y-(a:ℍ)‖^2) / ∫ z, bump a n z ∂haarS

theorem ambient_smooth (a : Sphere) (n : ℕ) :
    ContDiff ℝ ∞ (ambient a n) :=
  (expNegInvGlue.contDiff.comp (contDiff_const.sub
    ((contDiff_id.sub contDiff_const).norm_sq ℝ))).div_const _

theorem ambient_agrees (a : Sphere) (n : ℕ) (y : Sphere) :
    ambient a n y = (angular a).val n y := by
  simp only [ambient,angular,normalized,bump, Subtype.dist_eq,dist_eq_norm]

theorem ambient_support (a : Sphere) (n : ℕ) (y : ℍ) (h : radius n ≤ dist y (a:ℍ)) :
    ambient a n y = 0 := by
  rw [dist_eq_norm] at h
  rw [ambient,expNegInvGlue.zero_of_nonpos
    (sub_nonpos.mpr (pow_le_pow_left₀ (radius_pos n).le h 2)),zero_div]

end
end Theory.Cylinder.LocalSource
