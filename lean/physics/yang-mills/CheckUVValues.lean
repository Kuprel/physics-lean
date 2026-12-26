import CheckUV
import CheckMassRate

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

namespace MatchedModel
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
variable {r : ℝ}

theorem tags_energy :
    M.data.tags timeAxis = fun _ => (⟨4,M.hierarchy.stress timeAxis timeAxis⟩ :
      M.hierarchy.Tag) := by
  funext i
  fin_cases i
  · rfl
  exact M.data.token_eq _

theorem scaled_pair (p : 0 < r) :
    M.hierarchy.correlation none (fun _ => M.scaledEnergy r) (r • oneStep) =
      ((r^8 : ℝ) : ℂ) * M.hierarchy.correlation none (M.data.tags timeAxis) (r • oneStep) := by
  obtain ⟨L,l⟩ := M.data.continuum.fieldSpace.multilinear none 2 _ (rescaled_step p)
  rw [M.tags_energy,l,l]
  change L (fun _ => (M.hierarchy.toLabel 4) (((r^4 : ℝ) : ℂ) •
    M.hierarchy.stress timeAxis timeAxis)) = _
  simp only [map_smul]
  rw [MultilinearMap.map_smul_univ,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,RingHom.id_apply,← Complex.ofReal_pow,← pow_mul]

theorem scaled_re (p : 0 < r) :
    (M.hierarchy.correlation none (fun _ => M.scaledEnergy r) (r • oneStep)).re =
      r^8 * M.energyPair r := by
  rw [M.scaled_pair p,Complex.re_ofReal_mul,energyPair,← M.data.density_axis p,
    WilsonLaplace.value,show M.data.density = M.data.column timeAxis from rfl,
    M.data.column_read,oneStep,← map_smul]
  rfl

theorem uv_pair :
    Tendsto (fun r : ℝ => r^8 * M.energyPair r) (𝓝[>] 0) (𝓝 (amplitude G.val)) := by
  refine Metric.tendsto_nhds.mpr fun ε p => ?_
  filter_upwards [self_mem_nhdsWithin, M.uv_bound _ (half_pos p)] with r f h
  rw [Real.dist_eq,← M.scaled_re f]
  refine lt_of_le_of_lt ?_ (half_lt_self p)
  apply le_trans _ h
  simpa only [Complex.sub_re,Complex.ofReal_re] using Complex.abs_re_le_norm
    (M.hierarchy.correlation none (fun _ => M.scaledEnergy r) (r • oneStep) -
      (amplitude G.val : ℂ))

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
#print axioms WilsonPublicCheck.MatchedModel.uv_pair
