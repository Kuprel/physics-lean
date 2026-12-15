import FromAxioms.MassiveClassification
import FromAxioms.LightExhaustion

/-!
# Wigner classification of positive-energy particles

For the Poincaré double cover in 3+1 dimensions, classify strongly
continuous irreducible unitary actions with nontrivial translations
and scalar momentum spectra in the closed future cone. The starting
Hilbert space has no assumed wavefunction model or internal dimension.
Spin and helicity are recorded in half units. The positive-radius
massless models also carry a sign for the full turn.
-/

namespace FromAxioms.AllParticles
open MeasureTheory SpinFrame SpinPoincare Wigner FrameChange SharpMass
open LittleCyclic ParticleTransfer SpinIrrep ContinuousSpin
noncomputable section

inductive Label where
  | massive (m : ℝ) (positive : 0 < m) (spin : ℕ)
  | helicity (weight : ℤ)
  | continuousSpin (radius : ℝ) (positive : 0 < radius) (sign : Bool)

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {U : SharpMass.Action H} {W : SharpMass.Action K}

def Represents (U : SharpMass.Action H) : Label → Prop
  | .massive _ hm n => Equivalent (K := ParticleHilbert.MassiveSpace hm n) U (massiveModel hm n).U
  | .helicity n => Equivalent (K := ParticleHilbert.LightSpace) U (lightModel n).U
  | .continuousSpin r _ s => Equivalent (K := Space) U (model r s).U

theorem light (R : Realization U lightFrames ShellMeasure.light) : ∃ l, Represents U l := by
  rcases LightExhaustion.classify (V := R.D) R.strong R.irreducible with
    ⟨n,T,e⟩ | ⟨r,pos,s,T,e⟩
  · refine ⟨.helicity n,by_model (K := ℂ) R (lightModel n) T ?_⟩
    exact e
  · refine ⟨.continuousSpin r pos s,by_model (K := Fiber) R (model r s) T ?_⟩
    exact e

theorem exhaustion [CompleteSpace H] (h : Eligible U) : ∃ l, Represents U l := by
  rcases MassiveClassification.reduction h with ⟨m,pos,n,e⟩|⟨R⟩
  · exact ⟨.massive m pos n,e⟩
  · exact light (Classical.choice R)

theorem between {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {D : SharpMass.Action F} (e : Equivalent U W) (f : Equivalent U D) : Equivalent W D := by
  obtain ⟨A,a⟩ := e
  obtain ⟨B,b⟩ := f
  refine ⟨A.symm.trans B,fun g x => ?_⟩
  obtain ⟨y,rfl⟩ := A.surjective x
  simp only [LinearIsometryEquiv.trans_apply,← a,A.symm_apply_apply,b]

set_option maxHeartbeats 500000 in
theorem unique {l t : Label} (e : Represents U l) (f : Represents U t) : l = t := by
  cases l <;> cases t <;> unfold Represents at e f
  · rename_i m hm n a ha b
    obtain ⟨rfl,rfl⟩ := (SpinLabels.massive_iff hm ha n b).mp (between e f)
    rfl
  · rename_i m hm n j
    exact False.elim (SpinLabels.massive_not_light hm n j (between e f))
  · rename_i m hm n r p s
    exact False.elim (ContinuousLabels.not_massive hm n r s (between e f))
  · rename_i n m hm j
    exact False.elim (SpinLabels.massive_not_light hm j n (between f e))
  · rename_i n j
    exact congrArg Label.helicity ((SpinLabels.light_iff n j).mp (between e f))
  · rename_i n r p s
    exact False.elim (ContinuousLabels.not_helicity p s n (between f e))
  · rename_i r p s m hm n
    exact False.elim (ContinuousLabels.not_massive hm n r s (between f e))
  · rename_i r p s n
    exact False.elim (ContinuousLabels.not_helicity p s n (between e f))
  · rename_i r p s a q b
    obtain ⟨rfl,rfl⟩ := (ContinuousLabels.labels p q s b).mp (between e f)
    rfl

theorem pullback (e : Equivalent U W) (h : Eligible W) : Eligible U := by
  obtain ⟨T,a⟩ := e
  constructor
  · intro x
    exact (T.symm.continuous.comp (h.strong (T x))).congr fun g => by
      simp [← a]
  · intro S c inv
    let P := S.comap T.symm.toLinearMap
    have mem (x : H) : T x ∈ P ↔ x ∈ S := by
      change T.symm (T x) ∈ S ↔ _
      rw [T.symm_apply_apply]
    have i (g : Lifted) (y : K) (hy : y ∈ P) : W g y ∈ P := by
      obtain ⟨x,rfl⟩ := T.surjective y
      rw [← a,mem]
      exact inv g x ((mem x).mp hy)
    rcases h.irreducible P (c.preimage T.symm.continuous) i with b|t
    · left
      ext x
      rw [← mem,b,Submodule.mem_bot,Submodule.mem_bot]
      exact map_eq_zero_iff T T.injective
    · right
      ext x
      rw [← mem,t]
      simp
  · obtain ⟨b,y,d⟩ := h.nontrivial
    obtain ⟨x,rfl⟩ := T.surjective y
    exact ⟨b,x,fun eq => d ((a _ x).symm.trans (congrArg T eq))⟩
  · intro x
    obtain ⟨ν,i,p,q⟩ := h.positive (T x)
    refine ⟨ν,i,p,fun L => ?_⟩
    rw [q,← a,T.inner_map_map]

theorem eligible_model {m : ℝ} {μ : Measure (Shell m)} {V : MomentumSpectrum.Rep μ K}
    (p : ParticleSpectrum.Particle V) : Eligible (H := Lp K 2 μ) V := by
  refine ⟨p.strong,p.irreducible,p.nontrivial,fun x => ?_⟩
  obtain ⟨ν,i,q,e⟩ := p.spectrum x
  exact ⟨ν,i,q.mono fun _ h => ⟨h.1.le,h.2.le.trans (neg_nonpos.mpr (sq_nonneg m))⟩,e⟩

theorem eligible {l : Label} (e : Represents U l) : Eligible U := by
  cases l <;> unfold Represents at e
  · rename_i m hm n
    exact pullback e (eligible_model (K := SpinPower.space n) (ParticleSpectrum.massive hm n))
  · rename_i n
    exact pullback e (eligible_model (K := ℂ) (ParticleSpectrum.light n))
  · rename_i r h s
    exact pullback e (eligible_model (K := Fiber) (ParticleSpectrum.continuous_spin h s))

/-- Exactly one massive spin, signed helicity, or positive-radius continuous
spin label, up to unitary equivalence of the full Poincaré action. -/
theorem all_particles [CompleteSpace H] (U : SharpMass.Action H) :
    Eligible U ↔ ∃! l : Label, Represents U l := by
  constructor
  · intro h
    obtain ⟨l,e⟩ := exhaustion h
    exact ⟨l,e,fun t f => unique f e⟩
  · rintro ⟨_,e,_⟩
    exact eligible e
end
end FromAxioms.AllParticles
