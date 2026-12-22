import CheckExcess
import CheckWick

/-!
# The short-distance coefficient of the unselected energy pair
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

open Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace FreeStress
open scoped Classical

def oneStep : Points 2 := placeFirst (axis timeAxis)

theorem oneStep_good : oneStep ∈ YangMills.separated 2 :=
  placeFirst_separated (nonzero_above (x:=axis timeAxis) (by simp [above,axis]))

theorem oneStep_delta : oneStep 0 - oneStep 1 = YM.basis timeAxis := by
  change (axis timeAxis : Spacetime) - 0 = _
  rw [sub_zero]
  rfl

theorem rescaled_step {r : ℝ} (p : 0 < r) :
    r • oneStep ∈ WilsonFamily.separated 2 := by
  rw [oneStep,← map_smul]
  exact placeFirst_separated (nonzero_above (spine_above timeAxis p))

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {r : ℝ}

def scaledEnergy (r : ℝ) : M.hierarchy.Tag :=
  ⟨4, ((r^4 : ℝ) : ℂ) • M.hierarchy.stress timeAxis timeAxis⟩

include M in
theorem amplitude_positive : 0 < amplitude G.val :=
  M.data.continuum.trace.amplitudePositive

theorem uv_bound (ε : ℝ) (p : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      ‖M.hierarchy.correlation none (fun _ => M.scaledEnergy r) (r • oneStep) -
        (amplitude G.val : ℂ)‖ ≤ ε := by
  obtain ⟨S,h⟩ := M.data.continuum.ultraviolet
  have k := h.mixed 2 0 (fun _ => ⟨0,0⟩) (fun _ => true)
    (fun _ => (timeAxis,timeAxis)) {oneStep} isCompact_singleton
    (singleton_subset_iff.mpr oneStep_good) ε p
  filter_upwards [k] with r d
  have u := d none oneStep (mem_singleton _)
  simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,← map_sub,
    LinearIsometryEquiv.norm_map,ite_true] at u
  rw [← reference_pair _ timeAxis timeAxis G.val oneStep_good oneStep_delta]
  exact u

/-- The plateau makes no contribution to the normalized short-distance limit. -/
theorem uv_excess :
    Tendsto (fun r : ℝ => r^8 * M.radialData.Y r) (𝓝[>] 0) (𝓝 (amplitude G.val)) := by
  have t : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have z := (t.pow 8).mul_const M.plateau
  simp only [zero_pow (by decide : (8:ℕ) ≠ 0),zero_mul] at z
  have h := M.uv_pair.sub z
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r p
  rw [M.radial_excess p,excess,mul_sub]

end MatchedModel

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.uv_excess
