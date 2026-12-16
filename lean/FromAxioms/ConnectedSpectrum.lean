import FromAxioms.WightmanCovariance
import FromAxioms.IsolatedMass
import FromAxioms.LocalVacuumCyclicity
import FromAxioms.FutureSpectrum

/-!
# The connected spectral measure of a smeared field

Starting with the reconstructed vacuum representation, derive the unique
finite momentum measure of each real test. Push it forward by invariant
mass squared and project onto an isolated shell. The measure is for the
smeared vector. Removing the test functions to produce a common invariant
distribution would require a separate disintegration argument.
-/
namespace FromAxioms.ConnectedSpectrum
noncomputable section
open WightmanDomain GramCompletion TranslationAlgebra MeasureTheory Filter Topology SpinFrame
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem subtract_vacuum (v x : H) (U : H ≃ₗᵢ[ℂ] H) (fix : U v = v)
    (unit : ⟪v,v⟫_ℂ = 1) :
    ⟪IsolatedMass.connected v x, U (IsolatedMass.connected v x)⟫_ℂ =
      ⟪x,U x⟫_ℂ - conj ⟪v,x⟫_ℂ * ⟪v,x⟫_ℂ := by
  have he : ⟪v,U x⟫_ℂ = ⟪v,x⟫_ℂ := by
    simpa only [fix] using U.inner_map_map (𝕜 := ℂ) v x
  have hs : ⟪x,v⟫_ℂ = conj ⟪v,x⟫_ℂ := (inner_conj_symm _ _).symm
  simp only [IsolatedMass.connected,map_sub,map_smul,fix,inner_sub_left,
    inner_sub_right,inner_smul_left,inner_smul_right,he,hs,unit]
  ring

abbrev Shift := Multiplicative Parameter

variable {T : Type*} [MulAction Shift T] {w : Moments T} {M : Model w.core}
  (D : Motion M Shift)
  (h : ∀ l r : List T, Continuous (fun g : Shift => w.W (l ++ r.map (g • ·))))

def translations : Action M.F where
  U L := D.U (Multiplicative.ofAdd L)
  zero x := by
    change D.U 1 x = x
    rw [map_one]
    rfl
  add L K x := by
    change D.U (Multiplicative.ofAdd L * Multiplicative.ofAdd K) x = _
    rw [map_mul]
    rfl
  strong x := (D.strong_continuity h x).comp continuous_ofAdd

def excitation (M : Model w.core) (f : T) :=
  IsolatedMass.connected (Ω M).val (M.j (ket [f]))

def twoPoint (w : Moments T) (f : T) (L : Parameter) :=
  w.W [f, Multiplicative.ofAdd L • f] - conj (w.W [f]) * w.W [f]

theorem connected_fourier (f : T) (L : Parameter) :
    charFunDual (JointMomentum.law (translations D h) (excitation M f)) L = twoPoint w f L := by
  rw [JointMomentum.characteristic]
  change ⟪excitation M f, D.U (Multiplicative.ofAdd L) (excitation M f)⟫_ℂ = _
  have e : ⟪(Ω M).val,M.j (ket [f])⟫_ℂ = w.W [f] := correlation M [] [f]
  unfold excitation
  rw [subtract_vacuum _ _ _ (D.vacuum _) (normalized M),D.coefficient,e]
  rfl

include D h in
theorem unique_measure (f : T) :
    ∃! μ : Measure Four, IsFiniteMeasure μ ∧ ∀ L, charFunDual μ L = twoPoint w f L := by
  refine ⟨JointMomentum.law (translations D h) (excitation M f),
    ⟨inferInstance,connected_fourier D h f⟩, ?_⟩
  rintro μ ⟨hμ,e⟩
  exact Measure.ext_of_charFunDual (funext fun L =>
    (e L).trans (connected_fourier D h f L).symm)

/-- Transform the test and its translated copy together. Translation
parameters transform by precomposition with the momentum matrix. -/
theorem covariance (B : Matrix (Fin 4) (Fin 4) ℝ) (hb : SpinStatistics.IsFrameChange B)
    (a : T → T) (inv : ∀ l, w.W (List.map a l) = w.W l)
    (act : ∀ L : Parameter, ∀ f : T, Multiplicative.ofAdd L • a f =
      a (Multiplicative.ofAdd (L.comp B.mulVecLin.toContinuousLinearMap) • f)) (f : T) :
    let μ := fun g => JointMomentum.law (translations D h) (excitation M g)
    μ (a f) = (μ f).map B.mulVec ∧
      IsolatedMass.masses (μ (a f)) = IsolatedMass.masses (μ f) := by
  let μ := fun g => JointMomentum.law (translations D h) (excitation M g)
  let b : Four →L[ℝ] Four := B.mulVecLin.toContinuousLinearMap
  have e : μ (a f) = (μ f).map b := by
    apply Measure.ext_of_charFunDual
    funext L
    unfold μ
    rw [charFunDual_map,connected_fourier,connected_fourier,twoPoint,twoPoint,act]
    have hv : w.W [a f] = w.W [f] := inv [f]
    have hw : w.W [a f, a (Multiplicative.ofAdd (L.comp b) • f)] =
        w.W [f, Multiplicative.ofAdd (L.comp b) • f] := inv [f, Multiplicative.ofAdd (L.comp b) • f]
    rw [hv,hw]
  exact ⟨e,(congrArg IsolatedMass.masses e).trans (IsolatedMass.invariant (μ f) B hb)⟩

/-- The spectrum condition expressed on diagonal vacuum words alone.
No Hilbert space, measure construction, or positivity of a generator
occurs in this hypothesis. -/
def WordSupport (w : Moments T) : Prop :=
  ∀ (l : List T) (μ : Measure Four), IsFiniteMeasure μ →
    (∀ L : Parameter, charFunDual μ L =
      w.W (l.reverse ++ l.map (Multiplicative.ofAdd L • ·))) →
    μ FutureSpectrum.coneᶜ = 0

/-- The subspace missing the forbidden momenta is closed. It contains
each vacuum word, so it contains the entire reconstruction. -/
theorem spectrum_from_words (pos : WordSupport w) (x : M.F) :
    ∀ᵐ p ∂JointMomentum.law (translations D h) x, 0 ≤ p 0 ∧ Wigner.interval p ≤ 0 := by
  let A := translations D h
  let d := JointMomentum.data A
  let N := d.nullSpace FutureSpectrum.coneᶜ
  have all (u : Words T) : M.j u ∈ N := by
    induction u using WightmanDomain.induction with
    | zero => rw [map_zero]; exact N.zero_mem
    | add v y hv hy => rw [map_add]; exact N.add_mem hv hy
    | smul a v hv => rw [map_smul]; exact N.smul_mem a hv
    | word l =>
      apply (d.null_iff _ _).mpr
      apply pos l _ (d.finite _)
      intro L
      rw [d.spectral]
      exact D.coefficient _ _ _
  have hx : x ∈ N := M.dense.induction_on x (d.closed _) all
  exact ae_iff.mpr ((d.null_iff x _).mp hx)

variable [CompleteSpace H] (A : Action H)

abbrev Observer := {v : Four // FutureSpectrum.Observer v}

theorem observer_spectrum (pos : WordSupport w) :
    LocalVacuumCyclicity.Spectrum (JointMomentum.data (translations D h))
      (fun b : Observer => FutureSpectrum.energy b.val) := by
  intro b x
  exact (spectrum_from_words D h pos x).mono fun p hp => (FutureSpectrum.dual p).mp hp b b.property

/-- For every inertial time direction use the lower bound of a single
generator for all copy counts. The comparison with copy energies is
an extra input, since A22 alone allows a negative bounded spectrum. -/
theorem support_of_copies {G : Type*} (s : G → Set ℝ) (bound : SourceNode.A22 s)
    (g : Observer → G) (vac : Observer → ℝ)
    (copies : ∀ b : Observer, ∀ x, ∀ᵐ p ∂JointMomentum.law A x, ∀ n : ℕ,
      ∃ e ∈ s (g b), e ≤ vac b + n * FutureSpectrum.energy b.val p) (x : H) :
    (∀ᵐ p ∂JointMomentum.law A x, 0 ≤ p 0 ∧ Wigner.interval p ≤ 0) ∧
    (∀ᵐ t ∂IsolatedMass.masses (JointMomentum.law A x), 0 ≤ t) := by
  have hp := LocalVacuumCyclicity.spectrum_of_copies (JointMomentum.data A)
    (fun b : Observer => FutureSpectrum.energy b.val) s bound g vac copies
  have cone := (FutureSpectrum.cone_iff A).mpr (fun v hv =>
    (SpectralEnergy.halfspace A _).mpr (fun y => hp ⟨v,hv⟩ y)) x
  exact ⟨cone, IsolatedMass.support (cone.mono fun _ h => h.2)⟩

def shell (s : ℝ) := JointMomentum.P A (IsolatedMass.measurable (measurableSet_singleton s))

open IsolatedMass in
/-- In the connected representation the overlap is computed by the
actual momentum projection. There is no independently specified atom. -/
theorem isolated_pole (f : T) {s δ : ℝ}
    (hn : shell (translations D h) s (excitation M f) ≠ 0)
    (hd : 0 < δ)
    (gap : Gap (masses (JointMomentum.law (translations D h) (excitation M f))) s δ) :
    let m := masses (JointMomentum.law (translations D h) (excitation M f))
    let y := shell (translations D h) s (excitation M f)
    m.real {s} = ‖y‖^2 ∧ 0 < m.real {s} ∧
      AnalyticAt ℂ (regular m s) (s:ℂ) ∧
      Tendsto (fun z : ℂ => (z-s) * propagator m z) (𝓝[≠] (s:ℂ)) (𝓝 ((‖y‖:ℂ)^2)) := by
  let A := translations D h
  exact pole (JointMomentum.data A) (Ω M).val (M.j (ket [f])) (shell A s (excitation M f))
    (MomentumProjection.law (JointMomentum.data A)
      (IsolatedMass.measurable (measurableSet_singleton s)) (excitation M f)) hn hd gap

end
end FromAxioms.ConnectedSpectrum
