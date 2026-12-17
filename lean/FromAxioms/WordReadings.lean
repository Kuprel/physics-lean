import FromAxioms.ConnectedSpectrum
import FromAxioms.ObserverReadings

/-!
# Distributional spectrum and diagonal vacuum words

Test the diagonal translated word against Fourier transforms of smooth
compactly supported momentum tests. Fourier inversion recovers the
integral against any finite representing measure. Smooth bumps then
exclude every support point outside the future cone. The distributional
condition makes no reference to the existence of a representing measure.
-/

namespace FromAxioms.WordReadings
noncomputable section
open MeasureTheory Filter Topology SpinFrame TranslationAlgebra FourierTransform
  WightmanDomain GramCompletion ConnectedSpectrum SourceNode
open scoped SchwartzMap RealInnerProductSpace

abbrev V := EuclideanSpace ℝ (Fin 4)
def coords : Four ≃L[ℝ] V := (EuclideanSpace.equiv (Fin 4) ℝ).symm

/-- The characteristic function uses the phase exp(iL(p)), whereas
the Schwartz transform uses ordinary frequencies. -/
def phase (x : V) : Parameter :=
  (2 * Real.pi) • ((InnerProductSpace.toDual ℝ V x).comp coords.toContinuousLinearMap)

theorem phase_apply (x : V) (p : Four) :
    phase x p = 2 * Real.pi * ⟪x,coords p⟫ := rfl

theorem inversion (μ : Measure Four) [IsFiniteMeasure μ] (f : 𝓢(V, ℂ)) :
    (∫ x : V, charFunDual μ (phase x) * (𝓕 f) x) = ∫ p, f (coords p) ∂μ := by
  let k := fun (x : V) (p : Four) =>
    Complex.exp ((phase x p : ℂ) * Complex.I) * (𝓕 f) x
  have hi : Integrable (Function.uncurry k) (volume.prod μ) := by
    refine ((𝓕 f).integrable (μ := volume)).norm.comp_fst μ |>.mono' ?_ ?_
    · apply Continuous.aestronglyMeasurable
      simp only [k,phase_apply]
      exact ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_fst.inner (coords.continuous.comp continuous_snd)))).mul
          continuous_const).cexp.mul ((𝓕 f).continuous.comp continuous_fst)
    · exact Eventually.of_forall fun z => by
        simp only [Function.uncurry,k,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,le_refl]
  calc
    _ = ∫ x, ∫ p, k x p ∂μ := by simp only [k,charFunDual_apply,integral_mul_const]
    _ = ∫ p, ∫ x, k x p ∂volume ∂μ := integral_integral_swap hi
    _ = _ := by
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      have h := congrArg (fun g : 𝓢(V, ℂ) => g (coords p))
        (fourierInv_fourier_eq (F := 𝓢(V, ℂ)) f)
      change (𝓕⁻ (𝓕 f)) (coords p) = f (coords p) at h
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at h
      simpa only [k,phase_apply,smul_eq_mul] using h

open FutureSpectrum

def localized (f : 𝓢(V, ℂ)) : Prop :=
  HasCompactSupport f ∧ tsupport f ⊆ coords.symm ⁻¹' coneᶜ

theorem detect (μ : Measure Four) [IsFiniteMeasure μ]
    (zero : ∀ f : 𝓢(V, ℂ), localized f → (∫ p, f (coords p) ∂μ) = 0) :
    μ coneᶜ = 0 := by
  suffices h : ∀ᵐ p ∂μ, p ∈ cone from ae_iff.mp h
  filter_upwards [Measure.support_mem_ae (μ := μ)] with p hp
  by_contra bad
  have nh := (closed.isOpen_compl.preimage coords.symm.continuous).mem_nhds
    (show coords p ∈ coords.symm ⁻¹' coneᶜ by simpa using bad)
  obtain ⟨b,loc,hk,smooth,bounds,unit⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) nh
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ b) := hk.comp_left rfl
  let f := hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp smooth)
  have eq := zero f ⟨hc,(tsupport_comp_subset (g := Complex.ofRealCLM)
    (by simp) b).trans loc⟩
  change (∫ q, (b (coords q) : ℂ) ∂μ) = 0 at eq
  have hiq : (∫ q, (b (coords q) : ℂ) ∂μ) = ((∫ q, b (coords q) ∂μ : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ) (μ := μ) (f := fun q => b (coords q))
  rw [hiq,Complex.ofReal_eq_zero] at eq
  have cont := smooth.continuous.comp coords.continuous
  have hi : Integrable (b ∘ coords) μ :=
    cont.integrable_of_hasCompactSupport (hk.comp_homeomorph coords.toHomeomorph)
  have pos : 0 < ∫ q, b (coords q) ∂μ := by
    apply (integral_pos_iff_support_of_nonneg (fun q => (bounds ⟨coords q,rfl⟩).1) hi).2
    exact (Measure.mem_support_iff_forall p).mp hp _
      (cont.isOpen_support.mem_nhds (show p ∈ Function.support (b ∘ coords) from
        show b (coords p) ≠ 0 by rw [unit]; exact one_ne_zero))
  exact pos.ne' eq

variable {T : Type*} [MulAction Shift T] {w : Moments T}

def distributional (w : Moments T) : Prop :=
  ∀ (l : List T) (f : 𝓢(V, ℂ)), localized f →
    (∫ x : V, w.W (l.reverse ++ l.map (Multiplicative.ofAdd (phase x) • ·)) *
      (𝓕 f) x) = 0

theorem word_support (test : distributional w) : WordSupport w := by
  intro l μ hμ rep
  apply detect μ
  intro f loc
  rw [← inversion]
  simp_rw [rep]
  exact test l f loc

theorem off_cone {μ : Measure Four} [IsFiniteMeasure μ]
    (support : ∀ᵐ p ∂μ, p ∈ cone) (f : 𝓢(V, ℂ)) (loc : localized f) :
    (∫ x : V, charFunDual μ (phase x) * (𝓕 f) x) = 0 := by
  rw [inversion]
  apply integral_eq_zero_of_ae
  filter_upwards [support] with p hp
  by_contra bad
  have out := loc.2 (subset_tsupport f (show coords p ∈ Function.support f from bad))
  exact out (by simpa using hp)

variable {M : Model w.core} (D : Motion M Shift)
    (h : ∀ l r : List T, Continuous (fun g : Shift => w.W (l ++ r.map (g • ·))))

abbrev diagonal (l : List T) :=
  JointMomentum.law (ConnectedSpectrum.translations D h) (M.j (ket l))

theorem transform (l : List T) (L : Parameter) :
    charFunDual (diagonal D h l) L =
      w.W (l.reverse ++ l.map (Multiplicative.ofAdd L • ·)) := by
  rw [diagonal,JointMomentum.characteristic]
  exact D.coefficient _ _ _

theorem of_diagonal (pos : ∀ l, ∀ᵐ p ∂diagonal D h l, p ∈ cone) :
    distributional w := by
  intro l f hf
  simp_rw [← transform D h l]
  exact off_cone (pos l) f hf

include D h in
theorem iff_words : distributional w ↔ WordSupport w := by
  refine ⟨word_support,fun test => of_diagonal D h fun l => ?_⟩
  exact spectrum_from_words D h test _

def samples (μ : Measure Four) : Set ℝ :=
  {x | ∃ v : Four, FutureSpectrum.Observer v ∧ ∃ K : Set Four, IsCompact K ∧
    x = ∫ p in K, energy v p ∂μ}

variable {G : Type*} {s : G → Set ℝ} {vac : ℝ}

theorem support_of_trials (μ : Measure Four) [IsFiniteMeasure μ]
    (bound : A22 s) {P : ℝ → ℕ → ℝ → Prop}
    (trials : A22.repeatable s vac (samples μ) P) :
    ∀ᵐ p ∂μ, p ∈ cone := by
  filter_upwards [Measure.support_mem_ae (μ := μ)] with p hp
  apply (dual p).mpr
  intro v hv
  by_contra! hn
  obtain ⟨r,hr,neg⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((energy v).continuous.continuousAt.eventually (gt_mem_nhds hn))
  have hm := (Measure.mem_support_iff_forall p).mp hp _ (Metric.closedBall_mem_nhds p hr)
  have ht : ∀ q ∈ Metric.closedBall p r, 0 < - energy v q :=
    fun q hq => neg_pos.mpr (neg hq)
  have pos : 0 < ∫ q in Metric.closedBall p r, - energy v q ∂μ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_closedBall).mono fun q hq => (ht q hq).le)
      ((energy v).continuous.neg.continuousOn.integrableOn_compact (isCompact_closedBall _ _))]
    exact lt_of_lt_of_le hm (measure_mono fun q hq => ⟨(ht q hq).ne',hq⟩)
  rw [integral_neg] at pos
  exact (neg_pos.mp pos).not_ge (ObserverReadings.nonnegative bound trials _
    ⟨v,hv,_,isCompact_closedBall p r,rfl⟩)

theorem measured (bound : A22 s) {P : List T → ℝ → ℕ → ℝ → Prop}
    (trials : ∀ l, A22.repeatable s vac (samples (diagonal D h l)) (P l)) :
    distributional w ∧ WordSupport w := by
  have test := of_diagonal D h fun l => support_of_trials _ bound (trials l)
  exact ⟨test,word_support test⟩

/-- The positive invariant-mass distribution for each smeared
vacuum-subtracted vector. No test-independent density is assumed. -/
theorem connected (test : distributional w) (f : T) :
    let μ := JointMomentum.law (ConnectedSpectrum.translations D h) (excitation M f)
    (∀ L, charFunDual μ L = twoPoint w f L) ∧
    (∀ᵐ t ∂IsolatedMass.masses μ, 0 ≤ t) ∧
    ∀ ν : Measure Four, IsFiniteMeasure ν → (∀ L, charFunDual ν L = twoPoint w f L) →
      IsolatedMass.masses ν = IsolatedMass.masses μ := by
  refine ⟨connected_fourier D h f, IsolatedMass.support
    ((spectrum_from_words D h (word_support test) _).mono fun _ hp => hp.2), ?_⟩
  intro ν _ rep
  apply congrArg IsolatedMass.masses
  exact Measure.ext_of_charFunDual (funext fun L =>
    (rep L).trans (connected_fourier D h f L).symm)

end
end FromAxioms.WordReadings
