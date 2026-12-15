import FromAxioms.ParticleSpectrum
import FromAxioms.SpinTwoSpectrum

/-!
# The momentum support of helicity packets

Transport a finite region of positive invariant measure to any desired
point of the light cone. The resulting indicator is a Hilbert vector.
Its translation coefficient detects that point in every neighborhood,
without assigning an eigenvector to a single momentum.
-/

namespace FromAxioms.GravitonMomentum
noncomputable section
open MeasureTheory Wigner SpinFrame SpinPoincare SpinTwoSpectrum BorelFrames
  MomentumSpectrum Set Filter Topology
open scoped ENNReal InnerProductSpace

theorem support_map {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [MeasurableSpace P] [MeasurableSpace Q] [OpensMeasurableSpace Q] {μ : Measure P}
    {x : P} (hx : x ∈ μ.support) {f : P → Q} (hf : Continuous f) (hm : Measurable f) :
    f x ∈ (μ.map f).support := by
  rw [Measure.mem_support_iff_forall] at hx ⊢
  intro U hU
  obtain ⟨V,hv,ho,hx'⟩ := mem_nhds_iff.mp hU
  apply lt_of_lt_of_le _ (measure_mono hv)
  rw [Measure.map_apply hm ho.measurableSet]
  exact hx _ ((ho.preimage hf).mem_nhds hx')

theorem region (p : Shell 0) : ∃ s : Set (Shell 0), MeasurableSet s ∧
    ShellMeasure.light s < ∞ ∧ p ∈ (ShellMeasure.light.restrict s).support := by
  obtain ⟨s,hs,hp,hf⟩ := ShellPackets.light_region
  obtain ⟨q,hq⟩ := Measure.nonempty_support
    (show ShellMeasure.light.restrict s ≠ 0 from fun e => hp.ne' (Measure.restrict_eq_zero.mp e))
  obtain ⟨A,hA⟩ := SpinOrbit.massless q
  obtain ⟨B,hB⟩ := SpinOrbit.massless p
  let G := B * A⁻¹
  let H := fun x : Shell 0 => G⁻¹ • x
  let F := fun x : Shell 0 => G • x
  have e : F q = p := by rw [← hA,← hB]; simp [F,G,mul_smul]
  have he : F ⁻¹' (H ⁻¹' s) = s := by ext; simp [H,F]
  have h := ShellMeasure.light_invariant G
  have k := ShellMeasure.light_invariant G⁻¹
  have m : MeasurableSet (H ⁻¹' s) := k.measurable hs
  refine ⟨_,m,lt_of_eq_of_lt (k.measure_preimage hs.nullMeasurableSet) hf,?_⟩
  have d := Measure.restrict_map (μ := ShellMeasure.light) (f := F) h.measurable m
  rw [he,show Measure.map F ShellMeasure.light = ShellMeasure.light from h.map_eq] at d
  rw [d,← e]
  exact support_map (f := F) hq ((continuous_const (y := G)).smul continuous_id) h.measurable

theorem packet (p : Shell 0) : ∃ f : ParticleHilbert.LightSpace,
    p.momentum ∈ (distribution f).support := by
  obtain ⟨s,hs,hf,hp⟩ := region p
  let f := indicatorConstLp 2 hs hf.ne (1:ℂ)
  have e : density f =ᵐ[ShellMeasure.light] s.indicator 1 := by
    have h : ⇑f =ᵐ[ShellMeasure.light] s.indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn
    filter_upwards [h] with x hx
    by_cases he : x ∈ s <;> simp [density,hx,he]
  refine ⟨f,?_⟩
  rw [distribution,withDensity_congr_ae e,withDensity_indicator_one hs]
  exact support_map hp continuous_momentum continuous_momentum.measurable

def Null (p : Vec) : Prop := 0 < p 0 ∧ Wigner.interval p = 0

/-- The translation law of the actual spin representation determines the measure. -/
def Seen (n : ℤ) (p : Vec) : Prop :=
  ∃ (f : ParticleHilbert.LightSpace) (ν : Measure Vec), IsFiniteMeasure ν ∧
    (∀ L, charFunDual ν L = ⟪f,ParticleHilbert.light n (translate (displacement L)) f⟫_ℂ) ∧
    p ∈ ν.support

theorem seen_iff (n : ℤ) (p : Vec) :
    Seen n p ↔ ∃ f : ParticleHilbert.LightSpace, p ∈ (distribution f).support := by
  constructor
  · rintro ⟨f,ν,hf,h,hp⟩
    have e : ν = distribution f := by
      apply Measure.ext_of_charFunDual
      funext L
      rw [h, characteristic (light_law n)]
    exact ⟨f,e ▸ hp⟩
  rintro ⟨f,hp⟩
  exact ⟨f,distribution f,inferInstance,characteristic (light_law n) f,hp⟩

theorem sees (n : ℤ) {p : Vec} (hp : Null p) : Seen n p := by
  exact (seen_iff n p).mpr (packet ⟨p,by simpa using hp.2,hp.1⟩)

theorem only_null {n : ℤ} {p : Vec} (hp : Seen n p) :
    p ∈ closure {q | Null q} := by
  obtain ⟨f,hf⟩ := (seen_iff n p).mp hp
  refine Measure.support_subset_of_isClosed isClosed_closure ?_ hf
  filter_upwards [ParticleSpectrum.support f] with q hq
  exact subset_closure (show Null q from ⟨hq.1,by simpa using hq.2⟩)

/-- The double-cover labels ±4 describe helicity ±2. -/
def gravitons : Set Vec := {p | Seen 4 p ∨ Seen (-4) p}

end
end FromAxioms.GravitonMomentum
