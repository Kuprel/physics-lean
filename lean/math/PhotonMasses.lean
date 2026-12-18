import math.PhotonPair

/-!
# Sharp mass for one photon, atomless invariant mass for two

On the light cone each four-vector has zero invariant square. Fix a
nonzero one. Prescribing the invariant mass of the sum now prescribes
a single linear reading of the other. Such hyperplanes have zero
probability away from the vacuum, even for a lightlike normal.
-/
namespace Theory.MaxwellReadings.Radiation
noncomputable section
open SpinFrame MeasureTheory JointMomentum IsolatedMass
open scoped InnerProductSpace

def massLaw (x : space.F) := masses (law evolution x)

instance finite_mass (x : space.F) : IsFiniteMeasure (massLaw x) := by
  unfold massLaw masses
  infer_instance

theorem mass_zero (f : realTests) : ∀ᵐ p ∂law evolution (single f), square p = 0 := by
  filter_upwards [Measure.support_mem_ae] with p hp
  have a : SpinStatistics.interval p = 0 := (massless f hp).2
  rw [square,a,neg_zero]

theorem mass_sum (p q : Four) :
    square (p+q) = square p + square q + 2 * FutureSpectrum.energy p q := by
  simp only [square,SpinStatistics.interval,Pi.add_apply,FutureSpectrum.eval,FutureSpectrum.spatial]
  ring

theorem pairing_nonzero {p : Four} (hp : p ≠ 0) : FutureSpectrum.energy p ≠ 0 := by
  rw [FutureSpectrum.energy,neg_ne_zero]
  intro e
  apply hp
  rw [← SharpMass.unpair p,e]
  exact Matrix.mulVec_zero Gauge.metric

theorem no_tip {x : space.F} (hx : ⟪ground,x⟫_ℂ = 0) : ∀ᵐ p ∂law evolution x, p ≠ 0 := by
  let v : Four := ![1,0,0,0]
  have hv : v ≠ 0 := fun e => one_ne_zero (congrFun e 0 : (1 : ℝ) = 0)
  simp only [ae_iff,ne_eq,not_not]
  apply measure_mono_null _ (excited_reading (pairing_nonzero hv) 0 hx)
  rintro p (h : p = 0)
  exact h.symm ▸ map_zero _

theorem pair_atomless (f : realTests) (s : ℝ) : massLaw (pair f) {s} = 0 := by
  let μ := law evolution (single f)
  let A := square ⁻¹' ({s} : Set ℝ)
  have m : MeasurableSet A := measurableSet_singleton s |>.preimage IsolatedMass.measurable
  have h : (μ ∗ μ) A = 0 := by
    have add : Measurable (fun t : Four × Four => t.1 + t.2) := measurable_fst.add measurable_snd
    rw [Measure.conv,Measure.map_apply add m]
    apply Measure.measure_prod_null_of_ae_null (m.preimage add)
    filter_upwards [mass_zero f,no_tip (single_orthogonal f)] with p hp hn
    change μ {q | square (p+q) = s} = 0
    have a := excited_reading (pairing_nonzero hn) (s/2) (single_orthogonal f)
    apply le_antisymm _ bot_le
    refine le_trans (measure_mono_ae ?_) a.le
    filter_upwards [mass_zero f] with q hq h
    change square (p+q) = s at h
    change FutureSpectrum.energy p q = s/2
    rw [mass_sum,hp,hq] at h
    linarith
  rw [massLaw,masses,Measure.map_apply IsolatedMass.measurable (measurableSet_singleton s),
    pair_law,Measure.add_apply]
  exact (congrArg₂ (· + ·) h h).trans (zero_add 0)

theorem mass_positive (x : space.F) : (massLaw x).support ⊆ Set.Ici 0 :=
  Measure.support_subset_of_isClosed isClosed_Ici
    (IsolatedMass.support ((spectrum x).mono fun _ hp => hp.2))

theorem mass_band (R : ℝ) (hr : 0 ≤ R) : ∃ f : realTests,
    ∀ s ∈ Set.Icc (0 : ℝ) (R^2), s ∈ (massLaw (pair f)).support := by
  obtain ⟨f,h⟩ := band R
  refine ⟨f,?_⟩
  rintro s ⟨a,b⟩
  let p : Four := ![Real.sqrt s,0,0,0]
  have hp : p ∈ FutureSpectrum.cone := by
    refine ⟨Real.sqrt_nonneg _,?_⟩
    simp [p,Wigner.interval,Real.sq_sqrt a,a]
  have hx : p ∈ (law evolution (pair f)).support :=
    (h p ((Real.sqrt_le_iff).mpr ⟨hr,b⟩)).2.mpr hp
  have he : square p = s := by simp [p,square,SpinStatistics.interval,Real.sq_sqrt a]
  have c : Continuous square := by unfold square SpinStatistics.interval; fun_prop
  exact he ▸ GravitonMomentum.support_map hx c c.measurable

theorem pair_masses (s : ℝ) : (∃ f, s ∈ (massLaw (pair f)).support) ↔ 0 ≤ s := by
  refine ⟨by rintro ⟨f,h⟩; exact mass_positive _ h,fun hs => ?_⟩
  obtain ⟨f,h⟩ := mass_band (Real.sqrt s) (Real.sqrt_nonneg _)
  exact ⟨f,h _ ⟨hs,(Real.sq_sqrt hs).symm.le⟩⟩

end
end Theory.MaxwellReadings.Radiation
