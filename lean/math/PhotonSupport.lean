import math.PhotonProbe
import math.PhotonDistribution
import math.ConeDensity

/-!
# Sharp single-particle support

Every single real test creates a vector supported on the light cone.
Conversely one real test suffices for any prescribed bounded portion
of that cone, including the tip. A support point means every open
neighborhood has positive weight.
-/
namespace Theory.MaxwellReadings.Radiation
noncomputable section
open SpinFrame MeasureTheory Set Filter Topology PhotonCone JointMomentum
open scoped SchwartzMap

theorem component_null (f : Test) (b : Bool) : (component f b).support ⊆ nullFront := by
  apply Measure.support_subset_of_isClosed closed_front
  apply (ae_map_iff cone_continuous.measurable.aemeasurable closed_front.measurableSet).mpr
  apply (ae_withDensity_iff (measurable_intensity f b)).mpr
  filter_upwards [chart_ae] with p hp _
  refine ⟨?_,?_⟩
  · rw [cone_energy]
    exact add_nonneg (le_of_lt hp.1.1) (le_of_lt hp.1.2)
  · simpa using Differential.null 1 hp

theorem massless (f : realTests) : (law evolution (single f)).support ⊆ nullFront := by
  rw [single_law,Measure.support_add]
  exact union_subset (component_null _ _) (component_null _ _)

theorem visible {f : Test} {b : Bool} {p : Point} (hp : p ∈ chart)
    (nz : amplitude f b 1 p ≠ 0) : cone p ∈ (component f b).support := by
  let _ := point_haar
  have op : IsOpen chart := (isOpen_Ioi.prod isOpen_Ioi).prod isOpen_Ioo
  have ae : ∀ᵐ u ∂MaxwellPackets.μ, intensity f b u ≠ 0 → cone u ∈ (component f b).support :=
    (ae_withDensity_iff (measurable_intensity f b)).mp
      (ae_of_ae_map cone_continuous.measurable.aemeasurable
        (Measure.support_mem_ae (μ := component f b)))
  rw [chart_measure,ae_restrict_iff' op.measurableSet] at ae
  let K := chartᶜ ∪ {u | amplitude f b 1 u = 0} ∪ cone ⁻¹' (component f b).support
  have ck : IsClosed K :=
    (op.isClosed_compl.union (isClosed_eq (amplitude_continuous f b) continuous_const)).union
      (Measure.isClosed_support.preimage cone_continuous)
  have full : ∀ᵐ u : Point ∂volume, u ∈ K := by
    filter_upwards [ae] with u hu
    by_cases h : u ∈ chart
    · by_cases a : amplitude f b 1 u = 0
      · exact Or.inl (Or.inr a)
      · exact Or.inr (hu h (ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero
          (norm_ne_zero_iff.mpr a)))))
    · exact Or.inl (Or.inl h)
  have mem : p ∈ (volume : Measure Point).support := by
    rw [Measure.support_eq_univ]
    exact mem_univ _
  exact (Measure.support_subset_of_isClosed ck full mem).resolve_left
    (fun h => h.elim (fun c => c hp) nz)

theorem support_of_symbol {f : 𝓢(Four, ℂ)} {q : Four} (hq : q ∈ nullFront)
    (nz : symbol f q ≠ 0) : q ∈ (law evolution (single (realPulse f))).support := by
  let K := {k | symbol f k = 0} ∪ (component (realPulse f) true).support
  have ck : IsClosed K := (isClosed_eq
    ((MaxwellReadings.spectrum f).continuous.comp frequency_continuous)
    continuous_const).union Measure.isClosed_support
  have sub : cone '' chart ⊆ K := by
    rintro _ ⟨p,hp,rfl⟩
    by_cases e : symbol f (cone p) = 0
    · exact Or.inl e
    · exact Or.inr (visible hp (pulse_visible hp e))
  rw [single_law,Measure.support_add]
  exact Or.inl ((closure_minimal sub ck (PhotonCone.dense hq)).resolve_left nz)

theorem single_band (R : ℝ) :
    ∃ f : realTests, ∀ q ∈ nullFront, ‖q‖ ≤ R → q ∈ (law evolution (single f)).support := by
  obtain ⟨f,h⟩ := cutoff R
  refine ⟨realPulse f,fun q hq b => support_of_symbol hq ?_⟩
  rw [h q b]
  exact one_ne_zero

end
end Theory.MaxwellReadings.Radiation
