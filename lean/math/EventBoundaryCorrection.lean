import math.EventSaturationLimit
import math.EventBlindProfiles

/-!
# Enforcing all image integrals at the energy boundary

The finite-dimensional correction is applied to the coefficient
of the cubic term. The central jet is thereby protected even
as the support of the initial perturbation shrinks.
-/
namespace Theory.EventGeometry.Spherical.Radial.Perturb
noncomputable section
open Real Set Filter Topology

namespace Saturation

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  (k : ι → Kernel) (s : κ → ℝ)

def requested (r : ℝ) : ℝ × ℝ := if r = 20 then (0,-1/8020) else 0

def limitVector (ι : Type*) (s : κ → ℝ) : ((ι → ℝ) × (ℝ × ℝ)) × (κ → ℝ × ℝ) :=
  ((0,(0,-1/8020)),fun i => requested (s i))

omit [Fintype ι] [Fintype κ] in
theorem converges :
    Tendsto (fun n => samples 20 k s (profile n)) atTop (𝓝 (limitVector ι s)) := by
  unfold limitVector
  apply Tendsto.prodMk_nhds
  · apply Tendsto.prodMk_nhds
    · exact tendsto_pi_nhds.mpr fun i => (k i).fades bounded (fun r h =>
        (off_center r h).fst_nhds)
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (initial n).symm)
  apply tendsto_pi_nhds.mpr
  intro i
  change Tendsto (fun n => (profile n).val (s i)) atTop (𝓝 (requested (s i)))
  by_cases h : s i = 20
  · rw [h,requested,if_pos rfl]
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (initial n).symm)
  rw [requested,if_neg h]
  exact off_center _ h

theorem correct {δ : ℝ} (d : 0 < δ) :
    ∀ᶠ n in atTop, ∃ g : jets 20, ‖onWindow 20 g‖ < δ ∧
      Silent k s (profile n + cube g) ∧ (profile n + cube g).val 20 = (0,-1/8020) := by
  let A := samples 20 k s
  let e := limitVector ι s
  have h : Tendsto (fun n : ℕ => (A.comp cube) ((n:ℝ) • basic n)) atTop
      (𝓝 (A (profile 0)-e)) := by
    have t := (tendsto_const_nhds (x:=A (profile 0))).sub (converges k s)
    apply t.congr'
    filter_upwards with n
    rw [LinearMap.comp_apply,decomposition,map_sub]
  obtain ⟨g,z,w⟩ := correction _ (onWindow 20) h
  filter_upwards [w.norm.eventually_lt_const (by simpa using d : ‖(0 : C(window 20,ℝ × ℝ))‖ < δ)]
    with n p
  have q := z n
  rw [LinearMap.comp_apply,map_sub,decomposition,map_sub,map_sub,
    sub_sub,sub_right_inj,← map_add] at q
  refine ⟨g n,p,⟨fun i => congrFun (congrArg Prod.fst (congrArg Prod.fst q)) i,
    fun i v => ?_⟩,congrArg Prod.snd (congrArg Prod.fst q)⟩
  exact (congrFun (congrArg Prod.snd q) i).trans (if_neg v)

end Saturation

end
end Theory.EventGeometry.Spherical.Radial.Perturb
