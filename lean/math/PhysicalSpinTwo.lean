import math.CurvaturePackets
import math.SpinTwoSpectrum

/-!
# Coverage by the joint spectrum of weak-field packets

Take the closed joint support of translation measures of the helicity
states and of the scalar curvature readouts of free metric packets.
The sets are obtained from matrix coefficients of translations. There
is no union over formal plane waves in the definition of the spectrum.
The extra channel vanishes in every stable model.
-/

namespace Theory.PhysicalSpinTwo
noncomputable section
open SpinTwoSpectrum GravitonMomentum CurvatureBranch CurvatureTranslations
  CurvaturePackets Forces VariationalResponse MeasureTheory Set Matrix
open scoped InnerProductSpace

def Reads (a b c d e : ℝ) (p : Vec) : Prop :=
  ∃ (f : Space) (ν : Measure Vec), Packet a b c d e f ∧ IsFiniteMeasure ν ∧
    (∀ L, charFunDual ν L = ⟪f,translation L f⟫_ℂ) ∧ p ∈ ν.support

def joint (a b c d e : ℝ) : Set Vec :=
  closure (gravitons ∪ {p | Reads a b c d e p})

variable {a b c d e : ℝ} {p : Vec}

theorem reads_iff : Reads a b c d e p ↔
    ∃ f, Packet a b c d e f ∧ p ∈ (CurvatureTranslations.measure f).support := by
  constructor
  · rintro ⟨f,ν,hf,hi,h,hp⟩
    have eq : ν = CurvatureTranslations.measure f := by
      apply Measure.ext_of_charFunDual
      funext L
      rw [h, characteristic]
    exact ⟨f,hf,eq ▸ hp⟩
  rintro ⟨f,hf,hp⟩
  exact ⟨f,_,hf,inferInstance,characteristic f,hp⟩

theorem spectrum_eq (hc : Conserves a b c d e) :
    joint a b c d e = closure (branches a c) := by
  apply Subset.antisymm
  · apply closure_minimal _ isClosed_closure
    rintro p (hp|hp)
    · apply closure_mono (show {q | Null q} ⊆ branches a c from fun _ h => Or.inl h)
      rcases hp with hp|hp <;> exact only_null hp
    obtain ⟨f,hf,hp⟩ := reads_iff.mp hp
    exact CurvaturePackets.support hc hf hp
  apply closure_mono
  rintro p (hp|⟨h,hp,hn⟩)
  · exact Or.inl (Or.inl (sees 4 hp))
  exact Or.inr (reads_iff.mpr (localize hc h hp hn))

/-- A choice of one frequency sign is needed only on the causal cone. -/
theorem orient_mode (hc : Conserves a b c d e) {k : Vec} {h : Field}
    (hm : Mode a b c d e k h) : orient k ∈ branches a c := by
  have hn : k ≠ 0 := by
    obtain ⟨i,j,l,m,hne⟩ := hm.2.2
    rintro rfl
    exact hne (by simp [riemann])
  have he : Wigner.interval (orient k) = Wigner.interval k := by
    unfold orient
    split
    · rfl
    simp [Wigner.interval]
  have ht : 0 < Wigner.interval k ∨ 0 < orient k 0 := by
    by_cases hz : k 0 = 0
    · left
      by_contra! hle
      unfold Wigner.interval at hle
      apply hn
      apply funext
      refine forall_fin4 hz ?_ ?_ ?_ <;> simp only [Pi.zero_apply] <;>
        nlinarith [sq_nonneg (k 1),sq_nonneg (k 2),sq_nonneg (k 3)]
    right
    unfold orient
    split
    · exact lt_of_le_of_ne (by assumption) (Ne.symm hz)
    exact neg_pos.mpr (lt_of_not_ge (by assumption))
  by_cases hz : Wigner.interval k = 0
  · exact Or.inl ⟨ht.resolve_left (not_lt.mpr hz.le),he.trans hz⟩
  exact Or.inr ⟨active_of_nonnull hc hm (by rwa [square]),by unfold allowed; rwa [he],by rwa [he]⟩

theorem covers (hc : Conserves a b c d e) : Covers a b c d e (joint a b c d e) := by
  intro k h hm
  rw [spectrum_eq hc,closure_closure]
  have e := subset_closure (orient_mode hc hm)
  unfold orient at e
  split at e
  · exact Or.inl e
  exact Or.inr e

theorem covariant (hc : Conserves a b c d e) : Covariant (joint a b c d e) := by
  rw [spectrum_eq hc]
  intro L
  have cont : Continuous (fun p => Wigner.toMatrix L *ᵥ p) := by
    apply continuous_pi
    intro i
    simp only [mulVec,dotProduct]
    fun_prop
  suffices MapsTo (fun p => Wigner.toMatrix L *ᵥ p) (branches a c) (branches a c) from
    fun p hp => this.closure cont hp
  intro p hp
  have h := Wigner.isFrame_toMatrix L
  have hf := h.forward (Wigner.toMatrix_time L) p
  have he := h.interval_mulVec p
  rcases hp with hp|⟨ha,hp,hn⟩
  · exact Or.inl ⟨hf hp.2.le hp.1,he.trans hp.2⟩
  refine Or.inr ⟨ha,?_,he.trans_ne hn⟩
  by_cases hz : 0 < Wigner.interval p
  · exact Or.inl (he.symm ▸ hz)
  exact Or.inr (hf (le_of_not_gt hz) (hp.resolve_left hz))

theorem null_closure : closure gravitons = closure {q | Null q} := by
  apply Subset.antisymm
  · apply closure_minimal _ isClosed_closure
    rintro _ (hp|hp) <;> exact only_null hp
  exact closure_mono fun _ hp => Or.inl (sees 4 hp)
end
end Theory.PhysicalSpinTwo

namespace Theory.PhysicalSpinTwo
noncomputable section
open SpinTwoSpectrum GravitonMomentum CurvatureBranch CurvatureTranslations
  CurvaturePackets Forces VariationalResponse MeasureTheory Set Matrix
open scoped InnerProductSpace

variable {a b c d e : ℝ} {p : Vec}

theorem action (hc : Conserves a b c d e) {E : ℝ}
    (hf : PremiseLinks.EnergyFloor (energies (joint a b c d e)) E) :
    Generates (quadratic a b c d e) a b c d e :=
  SpinTwoSpectrum.action hc (covers hc) (covariant hc) hf

theorem floor : PremiseLinks.EnergyFloor (energies (closure gravitons)) 0 := by
  rw [null_closure]
  rintro _ ⟨q,hq,rfl⟩
  have h : IsClosed {q : Vec | 0 ≤ q 0} := isClosed_le continuous_const (continuous_apply _)
  exact closure_minimal (s := {q : Vec | Null q}) (t := {q : Vec | 0 ≤ q 0})
    (fun _ hp => hp.1.le) h hq

theorem light_only (hc : Conserves a b c d e) (hs : Stable a b c d e) :
    joint a b c d e = closure gravitons := by
  obtain ⟨ha,hr⟩ := (stable_iff hc).mp hs
  rw [spectrum_eq hc,null_closure]
  obtain ⟨hb,h₁,h₂⟩ := (conserved_iff a b c d e).mp hc
  subst b d e
  have he := (Reciprocity.reciprocal_iff _ _ _ _ _).mp hr
  have hn : ¬Active a c := by
    intro h
    exact (h.resolve_left ha) he
  simp only [branches,hn,false_and,or_false]

/-- The physical energy bound and the plane-wave test give the same
answer. No branch of observable scalar curvature survives stability. -/
theorem criterion (hc : Conserves a b c d e) :
    (∃ E, PremiseLinks.EnergyFloor (energies (joint a b c d e)) E) ↔ Stable a b c d e := by
  constructor
  · rintro ⟨E,hf⟩
    exact (stable_iff hc).mpr
      ⟨SpinTwoSpectrum.nonzero hc (covers hc) (covariant hc) hf,
       SpinTwoSpectrum.reciprocal hc (covers hc) (covariant hc) hf⟩
  intro hs
  rw [light_only hc hs]
  exact ⟨0,floor⟩

theorem graviton_coverage (hc : Conserves a b c d e) (hs : Stable a b c d e) :
    Covers a b c d e gravitons := by
  have h := covers hc
  rw [light_only hc hs] at h
  simpa only [Covers,closure_closure] using h
end
end Theory.PhysicalSpinTwo
