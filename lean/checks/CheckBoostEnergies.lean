import checks.CheckBoostTranslation
import math.BoostSweep

/-!
# The physical Hamiltonian has no gaps above a positive spectral value

First take a joint momentum in the support of an actual state.
Apply boosts to that state and use continuity of the transformed energy.
Then take the closure over states.
-/
namespace WilsonPublicCheck.Motion
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open BoostAxis

theorem moved_energy (h : T.Reconstructed) (s : ℝ) (v : T.H.carrier) :
    energyLaw T (U T (-s) v) = (T.theory.energyMomentum.diagonal v).map (energy s) := by
  rw [energyLaw,diagonal h,Measure.map_map (show Measurable time from (spectrum T).measurable) (B s).continuous.measurable]
  rfl

theorem continuous_at_fixed (s : ℝ) : Continuous (energy s) := by
  change Continuous (fun p => B s p 3)
  fun_prop

theorem energy_support (h : T.Reconstructed) (v : T.H.carrier)
    {p : Spacetime} (a : p ∈ (T.theory.energyMomentum.diagonal v).support) (s : ℝ) :
    energy s p ∈ energies T := by
  apply support_subset T (U T (-s) v)
  rw [moved_energy h,Measure.mem_support_iff_forall]
  intro N b
  obtain ⟨O,o,q,k⟩ := mem_nhds_iff.mp b
  apply lt_of_lt_of_le _ (measure_mono o)
  rw [Measure.map_apply (continuous_at_fixed s).measurable q.measurableSet]
  exact (Measure.mem_support_iff_forall _).mp a _ ((continuous_at_fixed s).continuousAt
    (q.mem_nhds k))

theorem momentum_below {u r : ℝ} (e : u ∈ energies T) (p : 0 < u) (b : u < r) :
    ∃ v : T.H.carrier, ∃ z ∈ (T.theory.energyMomentum.diagonal v).support, time z ∈ Ioo 0 r := by
  obtain ⟨y,k,l⟩ := mem_closure_iff.mp e (Ioo 0 r) isOpen_Ioo ⟨p,b⟩
  obtain ⟨v,a⟩ := mem_iUnion.mp l
  have d := (Measure.mem_support_iff_forall _).mp a _ (isOpen_Ioo.mem_nhds k)
  rw [energyLaw,Measure.map_apply (show Measurable time from (spectrum T).measurable) measurableSet_Ioo] at d
  obtain ⟨z,m,w⟩ := Measure.nonempty_inter_support_of_pos d
  exact ⟨v,z,w,m⟩

theorem above (h : T.Reconstructed) {u r : ℝ} (e : u ∈ operatorEnergies T)
    (p : 0 < u) (b : u ≤ r) : r ∈ operatorEnergies T := by
  rw [generator_spectrum h] at e ⊢
  rcases b.eq_or_lt with rfl|q
  · exact e
  obtain ⟨v,z,k,j⟩ := momentum_below e p q
  obtain ⟨s,l⟩ := sweep (p := z) j.1 j.2.le
  exact l ▸ energy_support h v k s

end
end WilsonPublicCheck.Motion

#print axioms WilsonPublicCheck.Motion.moved_energy
#print axioms WilsonPublicCheck.Motion.continuous_at_fixed
#print axioms WilsonPublicCheck.Motion.energy_support
#print axioms WilsonPublicCheck.Motion.momentum_below
#print axioms WilsonPublicCheck.Motion.above
