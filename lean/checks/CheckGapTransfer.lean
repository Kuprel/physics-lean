import checks.CheckGapDirectional
import checks.CheckGapSignal
import physics.ChargeExclusion

/-!
# From the energy-density field to the full physical spectrum

Inside one reconstructed vacuum sector, absence of energies in
(0,m) for a single smeared energy-density field implies absence in
(0,m/2) for every state. The hypothesis concerns all Schwartz tests
of the selected field and allows a nonzero component at zero.
-/
namespace WilsonPublicCheck.Charge
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open ChargeDecay
variable {m : ℝ} {w : Word T}

theorem real_edges (h : T.Reconstructed) (P : Phases T) (e : excludes T m)
    (i : CompactWord T w) :
    Edge (T.theory.energyMomentum.diagonal (create T (product T w))) (m/2) := by
  intro b p q K t
  filter_upwards [uniform h P e i p q K t,uniform h P e i p q K (-t)] with r g f
  intro s u
  apply difference_bound
  · rw [h.axioms.w0.spectralRepresentation,h.axioms.w0.spectralRepresentation]
    exact g _ u
  rw [h.axioms.w0.spectralRepresentation,h.axioms.w0.spectralRepresentation]
  exact f _ u

theorem word_gap (h : T.Reconstructed) (P : Phases T) (e : excludes T m)
    (i : CompactWord T w) :
    energyLaw T (T.theory.fields.vector w).val (Ioo 0 (m/2)) = 0 := by
  rw [← product_vector,energyLaw,Measure.map_apply
    (show Measurable time from (spectrum T).measurable) measurableSet_Ioo]
  have u := (cone h.axioms (create T (product T w))).mono
    (fun z v => (Motion.cone_iff z).mp v)
  exact excluded u (real_edges h P e i)

theorem transfer (h : T.Reconstructed) (P : Phases T) (e : excludes T m) :
    Disjoint (operatorEnergies T) (Ioo 0 (m/2)) :=
  (compact_gap_window h isOpen_Ioo).mpr fun _ w => word_gap h P e w

variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

theorem energy_interval :
    Disjoint M.spectrum (Ioo 0 (M.energyRate/2)) := by
  obtain ⟨P⟩ := M.refinement.continuum.vacuumSectors
  exact transfer M.properties.1 P (density_exclusion M)

theorem energy_threshold :
    M.energyRate ≤ 2 * Motion.threshold M := by
  linarith only [(Motion.gap_iff M).mp (energy_interval M)]

end
end WilsonPublicCheck.Charge

#print axioms WilsonPublicCheck.Charge.real_edges
#print axioms WilsonPublicCheck.Charge.word_gap
#print axioms WilsonPublicCheck.Charge.transfer
#print axioms WilsonPublicCheck.Charge.energy_interval
#print axioms WilsonPublicCheck.Charge.energy_threshold
