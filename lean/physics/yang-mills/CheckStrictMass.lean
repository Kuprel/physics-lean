import CheckUV
import math.WilsonUltraviolet
import CheckUVValues

/-!
# Strict variation of the Wilson effective mass

For each matched refinement, every finite separation yields a positive
upper bound on the limiting rate. The limit at infinity remains to be
bounded away from zero.
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

open WilsonLaplace WilsonInvariant Real
namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {r s α : ℝ}

def effectiveMass := M.radialData.localMass

theorem propagates : Propagates M.radialData :=
  system_propagates M.data.density_balance M.data.density_positive M.data.density_anti
    M.density_limit fun _ p => M.density_above p

theorem uv_mass : Tendsto (fun t => t * M.effectiveMass t) (𝓝[>] 0) (𝓝 4) :=
  M.radialData.scaled_mass M.amplitude_positive M.uv_excess

theorem mass_origin : Tendsto M.effectiveMass (𝓝[>] 0) atTop :=
  M.radialData.mass_diverges M.amplitude_positive M.uv_excess

theorem mass_end : Tendsto M.effectiveMass atTop (𝓝 M.energyRate) :=
  M.radialData.rate_limit

theorem mass_strict : StrictAntiOn M.effectiveMass (Ioi 0) :=
  M.radialData.mass_strict M.propagates M.amplitude_positive M.uv_excess

theorem mass_above (p : 0 < r) : M.energyRate < M.effectiveMass r :=
  M.radialData.above_rate M.propagates M.amplitude_positive M.uv_excess p

theorem mass_pos (p : 0 < r) : 0 < M.effectiveMass r :=
  M.energyRate_nonneg.trans_lt (M.mass_above p)

theorem lap_strict (p : 0 < r) :
    0 < WilsonLaplace.value timeAxis (box M.data.density) r := by
  change 0 < M.radialData.L r
  rw [← M.radialData.mass_eq p]
  exact mul_pos (pow_pos (M.mass_pos p) _) (M.radialData.pos _ p)

theorem gram_strict (p : 0 < r) :
    WilsonLaplace.value timeAxis (box M.data.density) r ^ 2 <
      M.excess r * WilsonLaplace.value timeAxis (box (box M.data.density)) r := by
  rw [← M.radial_excess p]
  exact M.radialData.gram_strict M.propagates M.amplitude_positive M.uv_excess p

theorem mass_continuous : ContinuousOn M.effectiveMass (Ioi 0) := by
  intro t b
  exact (((M.radialData.dl t b).continuousAt.div
    (M.radialData.dy t b).continuousAt (M.radialData.pos _ b).ne').sqrt).continuousWithinAt

theorem mass_range : M.effectiveMass '' Ioi 0 = Ioi M.energyRate := by
  ext m
  constructor
  · rintro ⟨t,b,rfl⟩
    exact M.mass_above b
  intro h
  obtain ⟨x,b,e⟩ := ((tendsto_atTop.1 M.mass_origin m).and
    (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  obtain ⟨y,q,v⟩ := ((eventually_ge_atTop x).and
    (M.mass_end.eventually (gt_mem_nhds (mem_Ioi.mp h)))).exists
  have u : Icc x y ⊆ Ioi (0:ℝ) := fun _ i => lt_of_lt_of_le e i.1
  exact image_mono u (intermediate_value_Icc' q (M.mass_continuous.mono u) ⟨le_of_lt v,b⟩)

theorem unique_separation (p : M.energyRate < α) :
    ∃! r, 0 < r ∧ M.effectiveMass r = α := by
  obtain ⟨r,b,e⟩ := (show α ∈ M.effectiveMass '' Ioi 0 by
    rw [M.mass_range]; exact p)
  exact ⟨r,⟨b,e⟩,fun _ h => M.mass_strict.injOn h.1 b (h.2.trans e.symm)⟩

end MatchedModel

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.MatchedModel.uv_mass
#print axioms WilsonPublicCheck.MatchedModel.mass_strict
#print axioms WilsonPublicCheck.MatchedModel.mass_pos
#print axioms WilsonPublicCheck.MatchedModel.gram_strict
#print axioms WilsonPublicCheck.MatchedModel.mass_range
