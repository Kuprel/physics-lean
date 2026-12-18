import math.PhotonMasses
import math.PhotonHamiltonian

/-!
# Weight arbitrarily close to zero

One and the same test works for every observer and every resolution.
The positive low-energy weight is carried by vectors orthogonal to
the vacuum. A small invariant mass for the pair is a separate statement.
-/
namespace Theory.MaxwellReadings.Radiation
noncomputable section
open MeasureTheory SpinFrame Set Filter Topology JointMomentum PhotonCone
open scoped InnerProductSpace

theorem positive_near_zero {μ : Measure ℝ} (support : 0 ∈ μ.support)
    (pos : ∀ᵐ t ∂μ, 0 ≤ t) (zero : μ {0} = 0) {δ : ℝ} (hd : 0 < δ) :
    0 < μ (Ioo 0 δ) := by
  have a := (Measure.mem_support_iff_forall _).mp support (Iio δ) (Iio_mem_nhds hd)
  refine a.trans_le (measure_mono_ae ?_)
  have nz : ∀ᵐ t ∂μ, t ≠ 0 := by simpa [ae_iff] using zero
  filter_upwards [pos,nz] with t ht hn h
  exact ⟨lt_of_le_of_ne ht (Ne.symm hn),h⟩

theorem soft {x : space.F} (ortho : ⟪ground,x⟫_ℂ = 0)
    (sees : 0 ∈ (law evolution x).support) (v : Four) (hv : FutureSpectrum.Observer v)
    (δ : ℝ) (hd : 0 < δ) :
    0 < law evolution x {p | 0 < FutureSpectrum.energy v p ∧ FutureSpectrum.energy v p < δ} := by
  let L := FutureSpectrum.energy v
  let μ := law evolution x
  have a : 0 ∈ (μ.map L).support := by
    rw [← map_zero L]
    exact GravitonMomentum.support_map sees L.continuous L.measurable
  have b : ∀ᵐ t ∂μ.map L, 0 ≤ t := by
    apply (ae_map_iff L.measurable.aemeasurable measurableSet_Ici).mpr
    filter_upwards [spectrum x] with p hp using (FutureSpectrum.dual p).mp hp v hv
  have c : μ.map L {0} = 0 := by
    rw [Measure.map_apply L.measurable (measurableSet_singleton _)]
    exact excited_reading (energy_nonzero hv) 0 ortho
  have e := positive_near_zero a b c hd
  rw [Measure.map_apply L.measurable measurableSet_Ioo] at e
  exact e

theorem zero_null : (0 : Four) ∈ nullFront := by simp [nullFront,Wigner.interval]
theorem zero_future : (0 : Four) ∈ FutureSpectrum.cone := by
  simp [FutureSpectrum.cone,Wigner.interval]

theorem soft_photons :
    ∃ f : realTests, ∀ δ : ℝ, 0 < δ →
      0 < massLaw (pair f) (Ioo 0 δ) ∧
      ∀ v : Four, FutureSpectrum.Observer v →
        0 < law evolution (single f) {p | 0 < FutureSpectrum.energy v p ∧
          FutureSpectrum.energy v p < δ} ∧
        0 < law evolution (pair f) {p | 0 < FutureSpectrum.energy v p ∧
          FutureSpectrum.energy v p < δ} := by
  obtain ⟨f,h⟩ := band 0
  obtain ⟨a,b⟩ := h 0 le_rfl
  have u := a.mpr zero_null
  have w := b.mpr zero_future
  have c : Continuous IsolatedMass.square := by
    unfold IsolatedMass.square SpinStatistics.interval; fun_prop
  have hw : 0 ∈ (massLaw (pair f)).support := by
    have z : IsolatedMass.square 0 = 0 := by simp [IsolatedMass.square,SpinStatistics.interval]
    rw [← z]
    exact GravitonMomentum.support_map w c c.measurable
  refine ⟨f,fun δ hd => ⟨positive_near_zero hw ?_ (pair_atomless f 0) hd,
    fun v hv => ⟨soft (single_orthogonal f) u v hv δ hd,soft (pair_orthogonal f) w v hv δ hd⟩⟩⟩
  filter_upwards [Measure.support_mem_ae] with t ht using mass_positive _ ht

end
end Theory.MaxwellReadings.Radiation
