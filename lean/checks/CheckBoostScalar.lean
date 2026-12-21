import checks.CheckBoostType
import checks.CheckTraceWindows

/-!
# The scalar mass test at the intrinsic spectral threshold

The full Hamiltonian spectrum is a ray and the vacuum. A particle
at its lower endpoint would be an atom of invariant mass even though
every positive singleton has zero Hamiltonian projection.
-/
namespace WilsonPublicCheck.Motion
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open MassLaplace Real
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

theorem gap_target : MatchedGap ↔ ∀ G, ∃ N : MatchedModel G, 0 < threshold N := by
  rw [matched_gap_iff]
  apply forall_congr'
  intro G
  apply exists_congr
  intro N
  exact ⟨fun ⟨_,p,h⟩ => p.trans_le ((gap_iff N).mp h),
    fun p => ⟨_,p,(gap_iff N).mpr le_rfl⟩⟩

theorem mass_bound : Trace.mass M (Iio (threshold M)) = 0 :=
  Trace.gap_support M ((gap_iff M).mpr le_rfl)

theorem singleton (p : 0 < threshold M) :
    M.hierarchy.theory.energyMomentum.projection (time ⁻¹' {threshold M}) = 0 :=
  (projection_iff _ (measurableSet_singleton _)).mpr fun v =>
    no_atom M.properties.1 v p

theorem mass_at_edge (p : 0 < threshold M) :
    Tendsto (fun n : ℕ => M.tracePair (n+1:ℝ) /
      MassProfile.kernel (n+1:ℝ) (threshold M)) atTop
      (𝓝 ((Trace.mass M).real {threshold M})) :=
  Trace.gap_residue M p ((gap_iff M).mpr le_rfl)

theorem glueball :
    UnsolvedTargets.lightestScalarGlueball (fun N : MatchedModel G => N.spectrum) Trace.mass ↔
      ∃ N : MatchedModel G, 0 < threshold N ∧ ∃ η : ℝ, 0 < η ∧
        ∃ᶠ n in atTop, three (exp (-threshold N)) (exp (-(threshold N+η)))
          (Trace.scalarData N) n := by
  constructor
  · rintro ⟨N,m,η,_,d,_,_,l,u⟩
    obtain ⟨p,rfl⟩ := (least_iff N).mp l
    exact ⟨N,p,η,d,(three_iff (Trace.mass_reading N) (mass_bound N) d).mp u⟩
  rintro ⟨N,p,η,d,u⟩
  obtain ⟨_,_,_,_,_,z,b,_⟩ := N.properties
  exact ⟨N,threshold N,η,p,d,z,b,(least_iff N).mpr ⟨p,rfl⟩,
    (three_iff (Trace.mass_reading N) (mass_bound N) d).mpr u⟩

end
end WilsonPublicCheck.Motion

#print axioms WilsonPublicCheck.Motion.gap_target
#print axioms WilsonPublicCheck.Motion.mass_bound
#print axioms WilsonPublicCheck.Motion.singleton
#print axioms WilsonPublicCheck.Motion.mass_at_edge
#print axioms WilsonPublicCheck.Motion.glueball
