import checks.CheckSectorTransfer
import CheckUVValues

/-!
# The same leading energy singularity in every vacuum

The field labels are fixed. The perturbative phase comparison is
uniform over all the characters at a given radius.
-/
namespace WilsonPublicCheck.Sector
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open ChargeDecay MassLaplace Stress
variable {m : ℝ} {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

variable (A : Phases M.hierarchy) (j : M.hierarchy.Character)
open Charge (axisPair axis_mixture energy_pair axis_order labels)
open Trace (points)

open FreeStress

theorem scale_points (r : ℝ) :
    r • points (0,WilsonTime.along 1) = points (0,WilsonTime.along r) := by
  apply Trace.unpack.injective
  change (r • (0 : Spacetime),r • WilsonTime.along 1) = (0,WilsonTime.along r)
  rw [smul_zero,← Charge.along_eq]

theorem compare_phase :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i,
      |r^8 * (axisPair (energy A) i r - M.energyPair r)| ≤ 2 * r^((1:ℝ) - 1/2) := by
  let a := labels (energy A)
  let x := points (0,WilsonTime.along 1)
  have k : x ∈ YangMills.separated 2 := strict_separated (axis_order one_pos)
  have h := M.refinement.fixedFields.phaseBound 2 a {x} isCompact_singleton
    (singleton_subset_iff.mpr k) (1/2) (by norm_num)
  filter_upwards [h,self_mem_nhdsWithin] with r u p i
  have d := u x (mem_singleton _) (some i) none
  have e : (∑ j, (a j).1) = 8 := by
    change (∑ _ : Fin 2, (4:ℕ)) = 8
    norm_num
  rw [e,show r • x = _ from scale_points r] at d
  have v := (axis_mixture (energy A) M.properties.1 p).symm.trans (energy_pair M.data A p)
  change _ = M.energyPair r at v
  rw [← v]
  refine le_trans ?_ d
  simpa only [Complex.real_smul,Complex.re_ofReal_mul,Complex.sub_re] using!
    Complex.abs_re_le_norm ((r^8 : ℝ) • (M.hierarchy.correlation (some i) a
      (points (0,WilsonTime.along r)) - M.hierarchy.correlation none a
      (points (0,WilsonTime.along r))))

theorem phase_uv :
    Tendsto (fun r : ℝ => r^8 * axisPair (energy A) j r)
      (𝓝[>] 0) (𝓝 (amplitude G.val)) := by
  have t : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have z := (t.rpow_const (p:=1-1/2) (Or.inr (show (0:ℝ) ≤ 1-1/2 by norm_num))).const_mul 2
  rw [Real.zero_rpow (by norm_num),mul_zero] at z
  have k : Tendsto (fun r : ℝ => r^8 * (axisPair (energy A) j r - M.energyPair r))
      (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' _ z
    filter_upwards [compare_phase M A] with r b
    rw [Real.norm_eq_abs]
    exact b j
  have h := k.add M.uv_pair
  simpa only [zero_add,mul_sub,sub_add_cancel] using h

end
end WilsonPublicCheck.Sector

#print axioms WilsonPublicCheck.Sector.scale_points
#print axioms WilsonPublicCheck.Sector.compare_phase
#print axioms WilsonPublicCheck.Sector.phase_uv
