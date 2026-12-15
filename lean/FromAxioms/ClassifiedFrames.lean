import FromAxioms.AllParticles

/-!
# Reading the classification in arbitrary measurable frames

For each of the three labels, every Borel choice of frames gives the
wavefunction law of the classified action through a fixed unitary map.
-/

namespace FromAxioms.ClassifiedFrames
open MeasureTheory SpinFrame SpinPoincare Wigner FrameChange SharpMass
open ParticleTransfer SpinIrrep ContinuousSpin AllParticles
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : SharpMass.Action H}

def InFrames {m : ℝ} {p : Shell m} (U : SharpMass.Action H) (μ : Measure (Shell m))
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (D : HaarOrbit.Little p →* Module.End ℂ K) :=
  ∀ M : Section p, ∃ T : H ≃ₗᵢ[ℂ] Lp K 2 μ,
    ∀ g x, ⇑(T (U g x)) =ᵐ[μ] formula D M g (T x)

def Law (U : SharpMass.Action H) : Label → Prop
  | .massive _ hm n => InFrames (K := SpinPower.space n) (p := rest hm) U (ShellMeasure.massive hm)
      (SpinPower.spin hm n)
  | .helicity n => InFrames (K := ℂ) (p := lightRay) U ShellMeasure.light (SpinWave.helicity n)
  | .continuousSpin r _ s => InFrames (K := Fiber) (p := lightRay) U ShellMeasure.light (D r s)

theorem law {l : Label} (e : Represents U l) : Law U l := by
  cases l <;> unfold Represents at e <;> unfold Law
  · rename_i m hm n
    obtain ⟨A,a⟩ := e
    intro M
    obtain ⟨B,b⟩ := massive_equivalent hm n M
    refine ⟨A.trans B,fun g x => ?_⟩
    have v := b g (B (A x))
    rw [B.symm_apply_apply] at v
    change ⇑(B (A (U g x))) =ᵐ[ShellMeasure.massive hm] _
    rw [a]
    exact v
  · rename_i n
    obtain ⟨A,a⟩ := e
    intro M
    obtain ⟨B,b⟩ := light_equivalent n M
    refine ⟨A.trans B,fun g x => ?_⟩
    have v := b g (B (A x))
    rw [B.symm_apply_apply] at v
    change ⇑(B (A (U g x))) =ᵐ[ShellMeasure.light] _
    rw [a]
    exact v
  · rename_i r pos s
    obtain ⟨A,a⟩ := e
    intro M
    let : MeasurableSpace Fiber := borel _
    let : BorelSpace Fiber := ⟨rfl⟩
    obtain ⟨B,b⟩ := FrameChange.equivalent (V := Fiber) (D r s) (joint r s) (norm_D r s)
      ShellMeasure.light_invariant lightFrames M (model r s).U ((ContinuousSpin.induced r s).apply_ae)
    refine ⟨A.trans B,fun g x => ?_⟩
    have v := b g (B (A x))
    rw [B.symm_apply_apply] at v
    change ⇑(B (A (U g x))) =ᵐ[ShellMeasure.light] _
    rw [a]
    exact v

theorem classification [CompleteSpace H] (h : Eligible U) :
    ∃! l, Represents U l ∧ Law U l := by
  obtain ⟨l,e,u⟩ := (all_particles U).mp h
  exact ⟨l,⟨e,law e⟩,fun t f => u t f.1⟩

end
end FromAxioms.ClassifiedFrames
