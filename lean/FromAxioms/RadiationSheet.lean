import FromAxioms.RadiationFluid
import FromAxioms.ContractingCut

/-!
# A positive incoming entropy flux

Choose an interior cut c of a beam that was initially nonexpanding at
time zero. Require that the earlier null energy was at least half its
value at c, and that the preceding affine distance is at least a local
thermal length in the normalization of the ray. These conditions allow
the beam to contract before counting entropy from c onward.
-/

namespace FromAxioms.RadiationFluid
noncomputable section
open Matrix Real Set MeasureTheory Filter LightSheets Raychaudhuri Horizon

structure Optics where
  J : ℝ → Screen
  V : ℝ → Screen
  R : ℝ → Tensor

def Optics.beam (O : Optics) (P : Profile) : Beam :=
  ⟨O.J, O.V, O.R, P.tensor, P.flux, P.rate⟩

structure Propagation (O : Optics) (L : ℝ) : Prop where
  length : 0 ≤ L
  riemann : ∀ t ∈ Icc 0 L, RiemannSymmetries (O.R t)
  deviation : ∀ t ∈ Icc 0 L, Deviation O.J O.V (fun r => tidal (O.R r)) t
  regular : ∀ t ∈ Ico 0 L, 0 < (O.J t).det
  twistFree : (deformation O.J O.V 0).IsSymm
  nonexpanding : expansion O.J O.V 0 ≤ 0

def Sourced (O : Optics) (P : Profile) (G L : ℝ) : Prop :=
  ∀ t ∈ Icc 0 L, ∃ f : ℝ, contraction (O.R t) - (8 * π * G) • P.tensor t = f • eta

/-- The cut selection uses the fluid profile and the affine parameter only. -/
structure Cut (P : Profile) (ℏ L c : ℝ) : Prop where
  inside : c ∈ Ioo 0 L
  energy : ∀ t ∈ Ioo 0 c, P.energy c ≤ 2 * P.energy t
  distance : ℏ ≤ π * c * P.temp c * P.omega c

variable {P : Profile} {O : Optics} {G ℏ L c : ℝ}

theorem Propagation.evolution (h : Propagation O L) (hs : Sourced O P G L)
    (hp : P.Slow ℏ L) (hh : 0 < ℏ) : (O.beam P).Evolution G ℏ L :=
  ⟨h.length, h.riemann, hs, h.deviation, h.regular, h.twistFree, hp.continuous,
    fun _ ht => hp.hasDerivAt (Ioo_subset_Icc_self ht), fun _ ht => hp.gradient hh ht⟩

theorem Cut.initial (hc : Cut P ℏ L c) (h : Propagation O L) (hs : Sourced O P G L)
    (hp : P.Slow ℏ L) (hG : 0 < G) (hh : 0 < ℏ) :
    0 < P.flux c ∧ P.flux c ≤ -expansion O.J O.V c / (4 * (G * ℏ)) := by
  have hpos := hp.flux_pos (Ioo_subset_Icc_self hc.inside)
  have hθ : expansion O.J O.V c ≤ -(4 * π * G * c * P.energy c) :=
    (h.evolution hs hp hh).focusing_at_cut hG hc.inside h.nonexpanding hc.energy
  refine ⟨hpos, (le_div_iff₀ (by positivity)).mpr ?_⟩
  rw [P.energy_eq] at hθ
  have hdist := mul_le_mul_of_nonneg_left hc.distance
    (by positivity : 0 ≤ 4 * G * P.flux c)
  linarith


/-- The light-sheet conditions on the interval whose first cut is c. -/
theorem Cut.conditions (hc : Cut P ℏ L c) (h : Propagation O L) (hs : Sourced O P G L)
    (hp : P.Slow ℏ L) (hG : 0 < G) (hh : 0 < ℏ) :
    ((O.beam P).fromCut c).Conditions G ℏ (L - c) := by
  refine ⟨(h.evolution hs hp hh).fromCut ⟨hc.inside.1.le, hc.inside.2⟩, ?_⟩
  simpa only [Beam.fromCut, Optics.beam, expansion, deformation, add_zero] using
    (hc.initial h hs hp hG hh).2

theorem Cut.entropy_bounds (hc : Cut P ℏ L c) (h : Propagation O L) (hs : Sourced O P G L)
    (hp : P.Slow ℏ L) (hG : 0 < G) (hh : 0 < ℏ) :
    0 < ((O.beam P).fromCut c).entropy (L - c) ∧
    ((O.beam P).fromCut c).entropy (L - c) ≤
      ((O.J c).det - (O.J L).det) / (4 * (G * ℏ)) := by
  have hb := hc.conditions h hs hp hG hh
  refine ⟨?_, ?_⟩
  · have hl := sub_pos.mpr hc.inside.2
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
      ((hb.flow.mul hb.area_continuous).intervalIntegrable_of_Icc hl.le) _ hl
    intro t ht
    have ht' : c + t ∈ Icc 0 L :=
      ⟨(add_pos hc.inside.1 ht.1).le, by linarith [ht.2]⟩
    exact mul_pos (hp.flux_pos ht') (hb.regular t ⟨ht.1.le, ht.2⟩)
  · simpa only [Beam.area, Beam.fromCut, Optics.beam, add_zero, add_sub_cancel] using
      hb.bound hG hh

/-- Each generator can have its own starting and ending cuts. -/
theorem integrated {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (O : X → Optics) (P : X → Profile) (L c : X → ℝ) (hG : 0 < G) (hh : 0 < ℏ)
    (h : ∀ᵐ y ∂μ, Propagation (O y) (L y) ∧ Sourced (O y) (P y) G (L y) ∧
      (P y).Slow ℏ (L y) ∧ Cut (P y) ℏ (L y) (c y))
    (hs : Integrable (fun y => (((O y).beam (P y)).fromCut (c y)).entropy (L y - c y)) μ)
    (ha : Integrable (fun y => ((O y).J (c y)).det) μ)
    (hb : Integrable (fun y => ((O y).J (L y)).det) μ) :
    (∫ y, (((O y).beam (P y)).fromCut (c y)).entropy (L y - c y) ∂μ) ≤
      ((∫ y, ((O y).J (c y)).det ∂μ) - ∫ y, ((O y).J (L y)).det ∂μ) / (4 * (G * ℏ)) := by
  rw [← integral_sub ha hb, ← integral_div]
  refine integral_mono_ae hs ((ha.sub hb).div_const _) ?_
  filter_upwards [h] with y hy
  obtain ⟨ho, hsrc, hp, hc⟩ := hy
  exact (hc.entropy_bounds ho hsrc hp hG hh).2

end
end FromAxioms.RadiationFluid
