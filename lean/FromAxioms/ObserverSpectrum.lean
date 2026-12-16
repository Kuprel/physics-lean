import FromAxioms.LocalPairs

/-!
# Vacuum spectra from energy tests in inertial frames

A compact spectral window describes a filtered state. Its energy above
the vacuum must be nonnegative for every timelike observer. Each boost
acts isometrically on wave packets, with the tensor weight on a single
component. Recover the support and measure identities used in the
spin-statistics proof from these tests.
-/
namespace FromAxioms.ObserverSpectrum
open Filter Topology MeasureTheory Metric LorentzSpectrum SpectralBoost
  InteractingStatistics SpectralFields
noncomputable section

def observed (s v a b : ℝ) (p : Four) :=
  s * energy p.1 - v * (p.1.2 - p.1.1) - a * p.2.1 - b * p.2.2

/-- Scaling a future unit observer by a positive factor preserves the sign. -/
def floorTest (μ : Measure Four) :=
  ∀ s v a b, 0 < s → v^2 + a^2 + b^2 < s^2 →
    ∀ K : Set Four, IsCompact K → 0 ≤ ∫ p in K, observed s v a b p ∂μ

theorem window {μ : Measure Four} [IsFiniteMeasureOnCompacts μ] {f : Four → ℝ}
    (hf : Continuous f) (h : ∀ K : Set Four, IsCompact K → 0 ≤ ∫ p in K, f p ∂μ)
    {p : Four} (hp : p ∈ μ.support) : 0 ≤ f p := by
  by_contra! hn
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp (hf.continuousAt.eventually (gt_mem_nhds hn))
  have hm := (Measure.mem_support_iff_forall p).mp hp _ (Metric.closedBall_mem_nhds p hr)
  have ht : ∀ x ∈ closedBall p r, 0 < -f x :=
    fun x hx => neg_pos.mpr (hr' hx)
  have hpos : 0 < ∫ x in closedBall p r, -f x ∂μ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_closedBall).mono fun x hx => (ht x hx).le)
      (hf.neg.continuousOn.integrableOn_compact (isCompact_closedBall _ _))]
    exact lt_of_lt_of_le hm (measure_mono fun x hx => ⟨(ht x hx).ne',hx⟩)
  rw [integral_neg] at hpos
  exact (not_lt.mpr (h _ (isCompact_closedBall p r))) (neg_pos.mp hpos)

theorem cone (p : Four) (h : ∀ s v a b, 0 < s → v^2+a^2+b^2 < s^2 →
    0 ≤ observed s v a b p) : forward p := by
  let E := energy p.1
  let D := (p.1.2-p.1.1)^2 + p.2.1^2 + p.2.2^2
  have he : 0 ≤ E := by simpa [observed,E] using h 1 0 0 0 one_pos (by norm_num)
  have aux (s : ℝ) (hs : 0 < s) (hd : D < s^2) : D ≤ s*E := by
    have hh := h s _ _ _ hs hd
    unfold observed at hh
    dsimp [E,D]
    linarith
  have bound : D ≤ E^2 := by
    by_contra! bad
    rcases he.eq_or_lt with he|he
    · have hd : 0 < D := by nlinarith
      have ht := aux (D+1) (by linarith) (by nlinarith)
      rw [← he,mul_zero] at ht
      exact hd.not_ge ht
    · let s := (D+E^2)/(2*E)
      have hs : 0 < s := by
        have : 0 < D := lt_trans (by positivity) bad
        unfold s
        positivity
      have hs' : s * (2*E) = D+E^2 := div_mul_cancel₀ _ (by positivity)
      have hd : D < s^2 := by
        apply lt_of_mul_lt_mul_right _ (show 0 ≤ (2*E)^2 by positivity)
        rw [← mul_pow,hs']
        nlinarith only [sq_pos_of_pos (sub_pos.mpr bad)]
      linarith [aux s hs hd]
  dsimp [D,E,energy] at bound he
  have hc : p.2.1^2 + p.2.2^2 ≤ 4*p.1.1*p.1.2 := by linarith
  exact ⟨by nlinarith [sq_nonneg p.2.1,sq_nonneg p.2.2],
    by nlinarith [sq_nonneg p.2.1,sq_nonneg p.2.2],hc⟩

theorem support (μ : Measure Four) [IsFiniteMeasureOnCompacts μ] (h : floorTest μ) :
    ∀ᵐ p ∂μ, forward p := by
  filter_upwards [Measure.support_mem_ae (μ := μ)] with p hp
  apply cone
  intro s v a b hs hlt
  exact window (by unfold observed energy; fun_prop) (h s v a b hs hlt) hp

def frame (x : ℝ) (hx : 0 < x) : Four ≃ₜ Four where
  toFun := change x
  invFun := change x⁻¹
  left_inv := by
    rintro ⟨⟨u,v⟩,w⟩
    simp [change,boost,hx.ne']
  right_inv := by
    rintro ⟨⟨u,v⟩,w⟩
    simp [change,boost,hx.ne']
  continuous_toFun := by unfold change boost; fun_prop
  continuous_invFun := by unfold change boost; fun_prop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℕ}

/-- Real momentum packets and their transformations. The boost acts
on the state space by an isometry. -/
structure Packets (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : ℕ) where
  μ : Measure Four
  [finite : IsFiniteMeasureOnCompacts μ]
  floor : floorTest μ
  tempered : ∃ d : ℕ, Integrable (fun p => ((1 + energy p.1)^d)⁻¹) μ
  state : (Four → ℝ) → E
  intensity : ∀ f, Continuous f → HasCompactSupport f → ‖state f‖^2 = ∫ p, (f p)^2 ∂μ
  act : ℝ → E →ₗᵢ[ℝ] E
  transform : ∀ x : ℝ, 0 < x → ∀ f, Continuous f → HasCompactSupport f →
    state (f ∘ change x) = Real.sqrt (x^a/x^b) • act x (state f)

attribute [instance] Packets.finite

variable (P : Packets E a b)

theorem covariance (x : ℝ) (hx : 0 < x) :
    Measure.map (change x) P.μ = ENNReal.ofReal (x^a/x^b) • P.μ := by
  have : (Measure.map (change x) P.μ).Regular :=
    Measure.Regular.map (μ := P.μ) (frame x hx)
  have : (ENNReal.ofReal (x^a/x^b) • P.μ).Regular :=
    Measure.Regular.smul ENNReal.ofReal_ne_top
  apply Measure.ext_of_integral_eq_on_compactlySupported_nnreal
  intro g
  let f := (fun r : NNReal => Real.sqrt (r : ℝ)) ∘ g
  have hc : Continuous f := by unfold f; fun_prop
  have hk : HasCompactSupport f := g.hasCompactSupport.comp_left (by simp)
  have hch : Continuous (change x) := (frame x hx).continuous
  have hk' : HasCompactSupport (f ∘ change x) :=
    hk.comp_homeomorph (frame x hx)
  have ht : 0 ≤ x^a/x^b := by positivity
  have he := congrArg (fun w : E => ‖w‖^2) (P.transform x hx f hc hk)
  rw [P.intensity _ (hc.comp hch) hk',norm_smul,mul_pow,Real.norm_of_nonneg
    (Real.sqrt_nonneg _),Real.sq_sqrt ht,LinearIsometry.norm_map,P.intensity f hc hk] at he
  rw [integral_map hch.measurable.aemeasurable (by fun_prop),integral_smul_measure,
    ENNReal.toReal_ofReal ht,smul_eq_mul]
  simpa only [f,Function.comp_apply,Real.sq_sqrt (NNReal.coe_nonneg _)] using he

def spectralData : LorentzSpectrum.Data a b where
  μ := P.μ
  support := support P.μ P.floor
  growth := P.tempered
  real_boost := covariance P

variable {ι F H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [AddCommGroup F] [Module ℂ F] {n : ℕ}

/-- Diagonal vacuum data before imposing any support, covariance of
the measure, or exchange law. The two adjoint components have their
own packets. The common domain can be incomplete. -/
structure Multiplet (ι F H E : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [AddCommGroup F] [Module ℂ F] [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) where
  Ω : H
  X : ι → F →ₗ[ℂ] Module.End ℂ H
  adj : ι → ι
  conj : F → F
  adjoint : ∀ i f u v, inner ℂ u (X i f v) = inner ℂ (X (adj i) (conj f) u) v
  sep : F → F → Prop
  symm : ∀ f g, sep f g → sep g f
  vacuum : cyclic (fun i => X i) sep Ω
  up : ι → ℕ
  down : ι → ℕ
  rank : ∀ i, ∃ k, up i + down i = n + 2*k
  S : ∀ i, Packets E (up i) (down i)
  fourier : F →ₗ[ℂ] Four → ℂ
  norm : ∀ i f, ‖X i f Ω‖^2 = ∫ p, ‖fourier f p‖^2 ∂(S i).μ
  finite : ∀ i f, Integrable (fun p => ‖fourier f p‖^2) (S i).μ

variable (M : Multiplet ι F H E n)

def field : InteractingStatistics.Field ι F H n where
  Ω := M.Ω
  X := fun i => M.X i
  adj := M.adj
  conj := M.conj
  adjoint := M.adjoint
  sep := M.sep
  symm := M.symm
  vacuum := M.vacuum
  up := M.up
  down := M.down
  rank := M.rank
  S := fun i => spectralData (M.S i)
  -- The proof reads the other ordering from S on the adjoint component.
  T := fun i => spectralData (M.S i)
  fourier := M.fourier
  norm := M.norm

def linear : LinearTests (field M) where
  states := fun i => {
    toFun := fun f => M.X i f M.Ω
    map_add' := fun f g => by simp
    map_smul' := fun c f => by simp
  }
  state := fun _ _ => rfl
  fourier := M.fourier
  transform := fun _ => rfl
  finite := M.finite

/-- MapID general-spin-statistics. No field exchange factor occurs
among the hypotheses. Local observability refers only to paired fields. -/
theorem general_spin_statistics
    (D : LocalPairs.Lab (field M)) (T : LocalPairs.Translations (field M))
    (s2 : LocalPairs.causal (field M) D)
    (ha : ∀ i, M.adj (M.adj i) = i)
    (hu : ∀ i, M.up (M.adj i) = M.up i) (hd : ∀ i, M.down (M.adj i) = M.down i)
    (active : ∃ i v, M.X i v ≠ 0 ∧ Nonempty (SpacetimeFields.Tests (field M) i))
    (i j : ι) (f g : F) (sep : M.sep f g) :
    (Even n → M.X i f * M.X j g = M.X j g * M.X i f) ∧
    (Odd n → M.X i f * M.X j g = -(M.X j g * M.X i f)) :=
  LocalPairs.general_spin_statistics (field M) D T s2 (linear M) ha hu hd active i j f g sep

end
end FromAxioms.ObserverSpectrum
