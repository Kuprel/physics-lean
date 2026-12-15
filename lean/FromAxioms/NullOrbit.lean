import FromAxioms.SharpMass

/-!
# The spectral measure class is fixed by covariance

A Borel set is invisible to all states exactly when it is null for d³p/E.
The proof transports null sets using Haar measure and transitivity.
Closedness of the spectral kernel and strong continuity remove exceptional frames.
-/

namespace FromAxioms.NullOrbit
open MeasureTheory Filter Wigner SpinFrame SpinPoincare BorelFrames SharpMass FrameChange
open HaarOrbit ShellMeasure ShellPackets
noncomputable section

variable {m : ℝ} {k : Shell m} (L : Section k)
  {μ : Measure (Shell m)} [SFinite μ] {s : Set Four}

def misses (s : Set Four) (p : Four) := ∀ᵐ A ∂haar, move A⁻¹ p ∉ s

include L in
theorem transitive (p q : Shell m) (h : misses s p.momentum) : misses s q.momentum := by
  let B := L.frame p * (L.frame q)⁻¹
  have e : B • q = p := by
    rw [show B = _ from rfl,mul_smul,inv_smul_eq_iff.mpr (L.sends q).symm,L.sends]
  filter_upwards [(measurePreserving_mul_left haar B).quasiMeasurePreserving.ae h] with A a
  change move (B*A)⁻¹ p.momentum ∉ s at a
  change (A⁻¹ • q).momentum ∉ s
  change ((B*A)⁻¹ • p).momentum ∉ s at a
  rw [_root_.mul_inv_rev,mul_smul,inv_smul_eq_iff.mpr e.symm] at a
  exact a

theorem swap (hs : MeasurableSet s) (ν : Measure Four) [SFinite ν] :
    (∀ᵐ A ∂haar, ∀ᵐ p ∂ν, move A⁻¹ p ∉ s) ↔ ∀ᵐ p ∂ν, misses s p := by
  have c : Continuous (fun z : Spinor × Four => move z.1⁻¹ z.2) :=
    (SpinTopology.continuous_matrix.comp continuous_fst.inv).matrix_mulVec continuous_snd
  exact Measure.ae_ae_comm (c.measurable hs.compl)

theorem swap_shell (hs : MeasurableSet s) :
    (∀ᵐ A ∂haar, ∀ᵐ p ∂μ, (A⁻¹ • p).momentum ∉ s) ↔ ∀ᵐ p ∂μ, misses s p.momentum := by
  have c : Continuous (fun z : Spinor × Shell m => (z.1⁻¹ • z.2).momentum) :=
    continuous_momentum.comp (continuous_fst.inv.smul continuous_snd)
  exact Measure.ae_ae_comm (c.measurable hs.compl)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {U : Action H}
  (h : Eligible U)

theorem missed_iff (x : H) (hs : MeasurableSet s) :
    (∀ᵐ p ∂(data h).μ x, misses s p) ↔
      ∀ᵐ A ∂haar, U ⟨0,A⁻¹⟩ x ∈ (data h).nullSpace s := by
  rw [← swap hs]
  have e (A : Spinor) : (∀ᵐ p ∂(data h).μ x, move A⁻¹ p ∉ s) ↔
      U ⟨0,A⁻¹⟩ x ∈ (data h).nullSpace s := by
    change _ ↔ ((data h).μ (U ⟨0,A⁻¹⟩ x)).real s = 0
    rw [(data h).null_iff,SharpMass.covariance,Measure.map_apply (move _).continuous.measurable hs]
    simp only [ae_iff,not_not,Set.preimage]
  simp_rw [e]

include L in
theorem null_iff (r : Region μ) (inv : ∀ A : Spinor, MeasurePreserving (fun p => A • p) μ μ)
    (shell : ∀ x, ∀ᵐ p ∂(data h).μ x, 0 < p 0 ∧ Wigner.interval p = -m^2)
    (hs : MeasurableSet s) :
    (∀ x, (data h).μ x s = 0) ↔ μ (Shell.momentum ⁻¹' s) = 0 := by
  constructor
  · intro null
    obtain ⟨a,x,n⟩ := h.nontrivial
    have : NeZero ((data h).μ x) := ⟨fun z => by
      have b := (data h).mass x
      rw [z] at b
      have e := norm_eq_zero.mp (sq_eq_zero_iff.mp (by simpa using b.symm))
      exact n (by rw [e,map_zero])⟩
    have u := (missed_iff h x hs).mpr (ae_of_all _ fun A => ((data h).null_iff _ _).mpr (null _))
    obtain ⟨p,hp,he⟩ := (u.and (shell x)).exists
    have q := transitive L (s := s) ⟨p,he.2,he.1⟩
    obtain ⟨A,hA⟩ := ((swap_shell (μ := μ) hs).mpr
      (ae_of_all _ fun y => q y hp)).exists
    have e := (inv A).quasiMeasurePreserving.ae hA
    simpa only [ae_iff,inv_smul_smul,not_not,Set.preimage] using e
  · intro null x
    obtain ⟨t,_,pos,_⟩ := r
    have : NeZero μ := ⟨fun z => by simp [z] at pos⟩
    have e : ∀ᵐ p ∂μ, p.momentum ∉ s := by simpa only [ae_iff,not_not,Set.preimage] using null
    obtain ⟨p,hp⟩ := ((swap_shell (μ := μ) hs).mp
      (ae_of_all _ fun A => (inv A⁻¹).quasiMeasurePreserving.ae e)).exists
    have w : ∀ᵐ v ∂(data h).μ x, misses s v := by
      filter_upwards [shell x] with v hv
      exact transitive L p ⟨v,hv.2,hv.1⟩ hp
    have c : Continuous (fun A : Spinor => U ⟨0,A⁻¹⟩ x) :=
      (h.strong x).comp (continuous_induced_rng.mpr (continuous_const.prodMk continuous_inv))
    have d := haar.dense_of_ae ((missed_iff h x hs).mp w)
    have y : U ⟨0,(1:Spinor)⁻¹⟩ x ∈ (data h).nullSpace s :=
      closure_minimal (Set.Subset.refl _) (((data h).closed s).preimage c) (d 1)
    rw [inv_one,show (⟨0,1⟩ : Lifted) = 1 from rfl,map_one] at y
    exact ((data h).null_iff x s).mp y

variable [CompleteSpace H]

/-- For some mass and the corresponding standard shell measure, the
spectral probabilities of all states together detect precisely its null sets. -/
theorem measure_class :
    ∃ (t : ℝ) (_ : 0 ≤ t) (ν : Measure (Shell t)),
      ((∃ ht : 0 < t, ν = massive ht) ∨
        (∃ ht : t = 0, ht ▸ ν = light)) ∧
      (∀ x, ∀ᵐ p ∂(data h).μ x, 0 < p 0 ∧ Wigner.interval p = -t^2) ∧
      ∀ s : Set Four, MeasurableSet s →
        ((∀ x, (data h).μ x s = 0) ↔ ν (Shell.momentum ⁻¹' s) = 0) := by
  obtain ⟨t,ht,shell⟩ := sharp_mass h
  rcases ht.eq_or_lt with e|pos
  · subst t
    exact ⟨0,le_rfl,light,Or.inr ⟨rfl,rfl⟩,shell,fun _ hs =>
      null_iff lightFrames h light_region light_invariant shell hs⟩
  · exact ⟨t,pos.le,massive pos,Or.inl ⟨pos,rfl⟩,shell,fun _ hs =>
      null_iff (restFrames pos) h (rest_region pos) (massive_invariant pos) shell hs⟩
end
end FromAxioms.NullOrbit
