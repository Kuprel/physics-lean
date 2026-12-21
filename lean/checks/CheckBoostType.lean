import checks.CheckBoostVisibility

/-!
# The null sets of the Hamiltonian spectral measure

For every matched model, the vacuum supplies the atom at zero.
A Borel set has zero projection exactly when it misses zero and
has zero Lebesgue measure on the positive ray above threshold.
-/
namespace WilsonPublicCheck.Motion
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

variable {S : Set ℝ}

theorem ground (h : T.Reconstructed) :
    energyLaw T T.theory.fields.vacuum.val = Measure.dirac 0 := by
  have d : T.theory.energyMomentum.diagonal T.theory.fields.vacuum.val =
      Measure.dirac 0 := by
    apply Measure.ext_of_charFun
    funext z
    rw [h.axioms.w0.spectralRepresentation,← T.theory.translationCompatibility,
      h.axioms.w2.vacuumInvariant,inner_self_eq_norm_sq_to_K,h.axioms.w1.domain.normalizedVacuum,
      charFun_dirac]
    simp
  rw [energyLaw,d,Measure.map_dirac]
  rfl

theorem projection_iff (T : Hierarchy C) (m : MeasurableSet S) :
    T.theory.energyMomentum.projection (time ⁻¹' S) = 0 ↔
      ∀ v : T.H.carrier, energyLaw T v S = 0 := by
  simp_rw [energyLaw_null_iff m]
  exact ⟨fun e x => by rw [e]; rfl,fun k => ContinuousLinearMap.ext k⟩

variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

theorem spectral_bound (v : M.hierarchy.H.carrier) :
    ∀ᵐ t ∂energyLaw M.hierarchy v, t = 0 ∨ threshold M ≤ t := by
  have b : ∀ᵐ t ∂energyLaw M.hierarchy v, t ∈ M.spectrum := by
    rw [MatchedModel.spectrum,generator_spectrum M.properties.1]
    exact (show ∀ᵐ t ∂energyLaw M.hierarchy v, t ∈ (energyLaw M.hierarchy v).support
      from Measure.support_mem_ae).mono fun _ h => support_subset _ _ h
  rw [ray] at b
  exact b

theorem spectral_null (m : MeasurableSet S) :
    (∀ v : M.hierarchy.H.carrier, energyLaw M.hierarchy v S = 0) ↔
      0 ∉ S ∧ volume (S ∩ Ioi (threshold M)) = 0 := by
  constructor
  · intro b
    refine ⟨fun h => ?_,missed M (m.inter measurableSet_Ioi)
      (fun v => measure_mono_null inter_subset_left (b v)) inter_subset_right⟩
    have a := b M.hierarchy.theory.fields.vacuum.val
    rw [ground M.properties.1,Measure.dirac_apply_of_mem h] at a
    exact one_ne_zero a
  rintro ⟨z,u⟩ v
  have a : volume (S ∩ Ici (threshold M)) = 0 := by
    apply measure_mono_null _ (measure_union_null u (measure_singleton (threshold M)))
    rintro x ⟨k,l⟩
    exact (show threshold M ≤ x from l).lt_or_eq.imp (fun w => ⟨k,w⟩) Eq.symm
  have w := vanishes M.properties.1 v (m.inter measurableSet_Ici) (fun x h =>
    lt_of_le_of_ne ((threshold_nonneg M).trans h.2) (fun e => z (e.symm ▸ h.1))) a
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [spectral_bound M v,measure_eq_zero_iff_ae_notMem.mp w] with x l k hx
  exact k ⟨hx,l.resolve_left (fun e => z (e ▸ hx))⟩

theorem spectral_type (m : MeasurableSet S) :
    M.hierarchy.theory.energyMomentum.projection (time ⁻¹' S) = 0 ↔
      0 ∉ S ∧ volume (S ∩ Ioi (threshold M)) = 0 :=
  (projection_iff _ m).trans (spectral_null M m)

end
end WilsonPublicCheck.Motion

#print axioms WilsonPublicCheck.Motion.ground
#print axioms WilsonPublicCheck.Motion.projection_iff
#print axioms WilsonPublicCheck.Motion.spectral_bound
#print axioms WilsonPublicCheck.Motion.spectral_null
#print axioms WilsonPublicCheck.Motion.spectral_type
