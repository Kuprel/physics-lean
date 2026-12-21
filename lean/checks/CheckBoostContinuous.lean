import checks.CheckBoostEnergies
import CheckMoments
import math.BoostNull

/-!
# Absolute continuity at positive Hamiltonian energies

For any null set above the vacuum, almost every boosted state has
zero spectral projection onto it. Strong continuity extends the
vanishing to the original state.
-/
namespace WilsonPublicCheck.Motion
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open BoostAxis

variable {S : Set ℝ}

theorem vanishes_almost (h : T.Reconstructed) (v : T.H.carrier)
    (m : MeasurableSet S) (p : S ⊆ Ioi 0) (u : volume S = 0) :
    ∀ᵐ s ∂(volume : Measure ℝ), energyLaw T (U T (-s) v) S = 0 := by
  have a : ∀ᵐ s ∂(volume : Measure ℝ), ∀ᵐ z ∂T.theory.energyMomentum.diagonal v,
      energy s z ∉ S := by
    apply (Measure.ae_ae_comm (p := fun s z => energy s z ∉ S)
      (continuous_energy.measurable m.compl)).mpr
    filter_upwards [cone_ae h v] with z hz
    rcases lt_or_ge 0 (time z) with l|l
    · exact measure_eq_zero_iff_ae_notMem.mp (orbit_null ((cone_iff _).mp hz) l m u)
    rw [cone_zero hz l]
    filter_upwards with s k
    have w := p k
    rw [energy,map_zero] at w
    exact lt_irrefl (0:ℝ) w
  filter_upwards [a] with s b
  rw [moved_energy h,Measure.map_apply (continuous_at_fixed s).measurable m]
  exact measure_eq_zero_iff_ae_notMem.mpr b

theorem vanishes (h : T.Reconstructed) (v : T.H.carrier)
    (m : MeasurableSet S) (p : S ⊆ Ioi 0) (u : volume S = 0) : energyLaw T v S = 0 := by
  let A := T.theory.energyMomentum.projection (time ⁻¹' S)
  have a : (fun s : ℝ => A (U T (-s) v)) =ᵐ[volume] (fun _ => 0) :=
    (vanishes_almost h v m p u).mono fun _ k => (energyLaw_null_iff m _).mp k
  have r := Measure.eq_of_ae_eq a (A.continuous.comp ((continuous_U T v).comp continuous_neg))
    continuous_const
  apply (energyLaw_null_iff m v).mpr
  have b := congrFun r 0
  rw [neg_zero,U_zero,ContinuousLinearMap.id_apply] at b
  exact b

theorem positive_ac (h : T.Reconstructed) (v : T.H.carrier) :
    (energyLaw T v).restrict (Ioi 0) ≪ volume := by
  intro s hs
  let b := toMeasurable volume s
  have m : MeasurableSet b := measurableSet_toMeasurable _ _
  have a : volume b = 0 := (measure_toMeasurable _).trans hs
  apply measure_mono_null (subset_toMeasurable volume s)
  rw [Measure.restrict_apply m]
  exact vanishes h v (m.inter measurableSet_Ioi) inter_subset_right
    (measure_mono_null inter_subset_left a)

theorem no_atom (h : T.Reconstructed) (v : T.H.carrier) {m : ℝ} (p : 0 < m) :
    energyLaw T v {m} = 0 :=
  vanishes h v (measurableSet_singleton _) (singleton_subset_iff.mpr p) (measure_singleton _)

end
end WilsonPublicCheck.Motion

#print axioms WilsonPublicCheck.Motion.vanishes_almost
#print axioms WilsonPublicCheck.Motion.vanishes
#print axioms WilsonPublicCheck.Motion.positive_ac
#print axioms WilsonPublicCheck.Motion.no_atom
