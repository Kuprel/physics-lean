import checks.CheckTraceWardEdge
import math.JointShellTail

/-!
# The selected phase's contribution to the full Wilson energy drop

The probability of a singleton can be zero. Full topological support
alone is not a positive lower bound on this probability.
-/
namespace WilsonPublicCheck.Trace
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open Stress JointShell
open Charge (selectedPair axisPair)
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)
  {v : M.hierarchy.H.carrier} {t r s m : ℝ}

def phaseWeight := M.hierarchy.phaseMeasure.real {M.hierarchy.selected}

theorem phase_nonneg : 0 ≤ phaseWeight M := measureReal_nonneg

theorem phase_pure (e : Subsingleton M.hierarchy.Character) : phaseWeight M = 1 := by
  let := M.properties.1.normalized
  have q : ({M.hierarchy.selected} : Set M.hierarchy.Character) = univ :=
    eq_univ_of_forall fun i => e.elim _ _
  rw [phaseWeight,q,probReal_univ]

theorem phase_drop (p : 0 < t) (a : t ≤ s) :
    phaseWeight M * (selectedPair M t - selectedPair M s) ≤
      M.energyPair t - M.energyPair s := by
  let P : Phases M.hierarchy := Classical.choice M.refinement.continuum.vacuumSectors
  let f (i : M.hierarchy.Character) := axisPair (energy P) i t - axisPair (energy P) i s
  have j := Charge.phase_integrable M P p
  have k := Charge.phase_integrable M P (p.trans_le a)
  have u : (∫ i, f i ∂M.hierarchy.phaseMeasure) = M.energyPair t - M.energyPair s := by
    unfold f
    rw [integral_sub j k,Charge.energy_pair M.data P p,Charge.energy_pair M.data P (p.trans_le a)]
    rfl
  rw [← u]
  have v : ∀ i, 0 ≤ f i := fun i =>
    sub_nonneg.mpr ((Charge.axis_positive (energy P) i M.properties.1 P).antitone p (p.trans_le a) a)
  have g := setIntegral_le_integral (s:={M.hierarchy.selected}) (show Integrable f _ from j.sub k)
    (ae_of_all _ v)
  rw [integral_singleton,smul_eq_mul] at g
  exact g

theorem energy_reading (P : Phases M.hierarchy)
    (u : Tendsto (energy P).vectors atTop (𝓝 v)) (p : 0 ≤ r) :
    energyValue (jointData M.properties.1 v).pairs r = selectedPair M (1+r) := by
  have k := (energy P).point_sample M.properties.1 P u p 0
  have q : sampleState M.hierarchy v r 0 = (energy P).pairKernel P (1+r) (0,0) := by
    linarith only [k]
  refine Eq.trans ?_ (q.trans (Charge.phase_origin (energy P) P _
    (show 0 < 1+r by positivity)))
  rw [energyValue,Data.pairs,integral_map
    ((jointData M.properties.1 v).mass_meas.prodMk (jointData M.properties.1 v).energy).aemeasurable
      (by unfold damp; fun_prop),sampleState]
  apply integral_congr_ae
  filter_upwards [cone_ae M.properties.1 v] with z hz
  change Real.exp (-r*time z) = oscillation r 0 z
  rw [oscillation,inner_zero_right,Real.cos_zero,one_mul,attenuation,
    max_eq_right ((norm_nonneg (spatial z)).trans hz)]

theorem selected_drop (p : 0 ≤ r) (j : r ≤ s) :
    energyValue (scalar (mass M)) r - energyValue (scalar (mass M)) s ≤
      selectedPair M (1+r) - selectedPair M (1+s) := by
  let P : Phases M.hierarchy := Classical.choice M.refinement.continuum.vacuumSectors
  obtain ⟨w,h⟩ := (energy P).limit M.properties.1 P
  rw [← energy_reading M P h p,← energy_reading M P h (p.trans j)]
  exact energy_drop (jointData M.properties.1 w).pairs_supported (scalar_lower M P h) p j

theorem scalar_zero : Tendsto (energyValue (scalar (mass M))) atTop (𝓝 0) := by
  let P : Phases M.hierarchy := Classical.choice M.refinement.continuum.vacuumSectors
  obtain ⟨w,h⟩ := (energy P).limit M.properties.1 P
  exact scalar_limit (mass_law M) (jointData M.properties.1 w).pairs_supported (scalar_lower M P h)

end
end WilsonPublicCheck.Trace

#print axioms WilsonPublicCheck.Trace.phaseWeight
#print axioms WilsonPublicCheck.Trace.phase_nonneg
#print axioms WilsonPublicCheck.Trace.phase_pure
#print axioms WilsonPublicCheck.Trace.phase_drop
#print axioms WilsonPublicCheck.Trace.energy_reading
#print axioms WilsonPublicCheck.Trace.selected_drop
#print axioms WilsonPublicCheck.Trace.scalar_zero
