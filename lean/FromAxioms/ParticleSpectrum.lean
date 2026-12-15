import FromAxioms.ContinuousLabels

/-!
# Positive energy and nontrivial translations

All vector spectral measures are carried by the future mass shell.
The origin has zero weight even in a massless representation. A vector
fixed by translations would have all its weight at the origin.
-/

namespace FromAxioms.ParticleSpectrum
open MeasureTheory Filter Wigner SpinFrame SpinPoincare MomentumSpectrum SpinIrrep
open scoped ENNReal ContinuousSpin
noncomputable section

variable {m : ℝ} {μ : Measure (Shell m)}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

omit [InnerProductSpace ℂ V] in
theorem support (f : Lp V 2 μ) :
    ∀ᵐ p ∂distribution f, 0 < p 0 ∧ Wigner.interval p = -m^2 := by
  have me : MeasurableSet {p : Four | 0 < p 0 ∧ Wigner.interval p = -m^2} := by
    apply MeasurableSet.inter (measurableSet_lt measurable_const (measurable_pi_apply 0))
    apply IsClosed.measurableSet
    apply isClosed_eq _ continuous_const
    unfold Wigner.interval
    fun_prop
  exact (ae_map_iff BorelFrames.continuous_momentum.measurable.aemeasurable me).mpr
    (ae_of_all _ fun p => ⟨p.energy_pos,p.on_shell⟩)

theorem no_fixed {U : Rep μ V} (law : TranslationLaw U) (f : Lp V 2 μ)
    (fixed : ∀ a, U (translate a) f = f) : f = 0 := by
  let ν := distribution f
  have e : ν = ν.map (fun _ => (0 : Four)) := by
    apply Measure.ext_of_charFunDual
    funext L
    have h : charFunDual ν L = charFunDual ν 0 := by
      rw [characteristic law,characteristic law,fixed,fixed]
    rw [h,charFunDual_apply,charFunDual_apply,integral_map measurable_const.aemeasurable]
    · simp
    · exact (show Continuous (fun x => Complex.exp (↑(L x) * Complex.I)) by fun_prop).aestronglyMeasurable
  let s := {p : Four | 0 < p 0}
  have ms : MeasurableSet s := measurableSet_lt measurable_const (measurable_pi_apply 0)
  have a : ν s = 0 := by
    rw [e,Measure.map_apply measurable_const ms]
    simp [s]
  have pre : (@Shell.momentum m) ⁻¹' s = Set.univ :=
    Set.eq_univ_of_forall fun p => p.energy_pos
  unfold ν distribution at a
  rw [Measure.map_apply BorelFrames.continuous_momentum.measurable ms,pre] at a
  have z := (withDensity_eq_zero_iff (MomentumSpectrum.borel f).aemeasurable).mp
    (Measure.measure_univ_eq_zero.mp a)
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [z] with p hp
  have b : ‖f p‖^2 = (0:ℝ) := (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) le_rfl).mp
    (hp.trans ENNReal.ofReal_zero.symm)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp b)

structure Particle (U : Rep μ V) : Prop where
  separable : TopologicalSpace.SeparableSpace (Lp V 2 μ)
  strong : ∀ f, Continuous (fun g => U g f)
  irreducible : Irreducible U
  nontrivial : ∃ a f, U (translate a) f ≠ f
  spectrum : ∀ f, ∃ ν : Measure Four, IsFiniteMeasure ν ∧
    (∀ᵐ p ∂ν, 0 < p 0 ∧ Wigner.interval p = -m^2) ∧
    ∀ L, charFunDual ν L = inner ℂ f (U (translate (displacement L)) f)

theorem particle [SFinite μ] [SecondCountableTopology V] {U : Rep μ V}
    (law : TranslationLaw U) (strong : ∀ f, Continuous (fun g => U g f))
    (irr : Irreducible U) (packet : ∃ f : Lp V 2 μ, f ≠ 0) : Particle U := by
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  refine ⟨inferInstance,strong,irr,?_,fun f => ⟨_,inferInstance,support f,characteristic law f⟩⟩
  obtain ⟨f,n⟩ := packet
  by_contra! fixed
  exact n (no_fixed law f (fun a => fixed a f))

theorem massive (hm : 0 < m) (n : ℕ) : Particle (μ := ShellMeasure.massive hm)
    (V := SpinPower.space n) (massiveModel hm n).U :=
  particle (V := SpinPower.space n) (massiveModel hm n).law (ParticleHilbert.massive_strong hm n)
    (massive_irreducible hm n) (ShellPackets.rest_packet hm n)

theorem light (n : ℤ) : Particle (ParticleHilbert.light n) :=
  particle (light_law n) (ParticleHilbert.light_strong n) (light_irreducible n)
    ShellPackets.light_packet

theorem continuous_spin {r : ℝ} (hr : 0 < r) (s : Bool) :
    Particle (μ := ShellMeasure.light) (V := ContinuousSpin.Fiber) (ContinuousSpin.model r s).U :=
  particle (V := ContinuousSpin.Fiber) (ContinuousSpin.model r s).law
    (ContinuousSpin.continuous r s) (ContinuousLabels.irreducible hr s) ContinuousLabels.packet

end
end FromAxioms.ParticleSpectrum
