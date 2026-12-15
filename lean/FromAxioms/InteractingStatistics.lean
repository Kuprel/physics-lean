import FromAxioms.LorentzSpectrum

/-!
# Spin and statistics on a common invariant domain

Allow any number of smeared field components, including their adjoints.
The complex pre-Hilbert domain need not be complete and its field
operators need not be bounded. Assume local cyclicity of the vacuum,
the positive two-point spectral representation and its boundary values
on separated test pairs. There is no hypothesis about higher correlation
functions or a particle expansion.

Locality initially allows any common complex exchange factor. We show
that a wrong choice makes the entire multiplet zero, then deduce the
operator identity on every pair of spacelike test functions.
-/
namespace FromAxioms.InteractingStatistics
open MeasureTheory Filter Topology LorentzSpectrum LocalSpin SmearedSpin
noncomputable section

variable {ι F H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Cyclicity in each spacelike complement, stated using invariant
subspaces so no completion of the operator domain is needed. -/
def cyclic (X : ι → F → Module.End ℂ H) (sep : F → F → Prop) (Ω : H) :=
  ∀ f (M : Submodule ℂ H), Ω ∈ M →
    (∀ j g, sep f g → ∀ v ∈ M, X j g v ∈ M) → Dense (M : Set H)

def localAt (X : ι → F → Module.End ℂ H) (sep : F → F → Prop) (z : ℂ) :=
  ∀ i j f g, sep f g → X i f * X j g = z • (X j g * X i f)

structure Field (ι F H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (twiceSpin : ℕ) where
  Ω : H
  X : ι → F → Module.End ℂ H
  adj : ι → ι
  conj : F → F
  adjoint : ∀ i f u v, inner ℂ u (X i f v) = inner ℂ (X (adj i) (conj f) u) v
  sep : F → F → Prop
  symm : ∀ f g, sep f g → sep g f
  vacuum : cyclic X sep Ω
  up : ι → ℕ
  down : ι → ℕ
  rank : ∀ i, ∃ k, up i + down i = twiceSpin + 2*k
  S : ∀ i, Data (up i) (down i)
  T : ∀ i, Data (up i) (down i)
  fourier : F → Four → ℂ
  norm : ∀ i f, ‖X i f Ω‖^2 = ∫ p, ‖fourier f p‖^2 ∂(S i).μ

variable {n : ℕ} (φ : Field ι F H n)

/-- A null vacuum vector forces the smeared operator to vanish. The
adjoint on the domain suffices for the final density argument. -/
theorem separating {z : ℂ} (hl : localAt φ.X φ.sep z) (i : ι) (f : F)
    (zero : φ.X i f φ.Ω = 0) : φ.X i f = 0 := by
  have hd : Dense (LinearMap.ker (φ.X i f) : Set H) := by
    refine φ.vacuum f _ zero ?_
    intro j g hfg v hv
    change φ.X i f v = 0 at hv
    change (φ.X i f * φ.X j g) v = 0
    rw [hl i j f g hfg,LinearMap.smul_apply,Module.End.mul_apply,hv,map_zero,smul_zero]
  apply LinearMap.ext
  intro v
  have h (u : H) : inner ℂ u (φ.X i f v) = 0 := by
    rw [φ.adjoint]
    have hc : IsClosed {w | inner ℂ (φ.X (φ.adj i) (φ.conj f) u) w = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    refine closure_minimal ?_ hc (hd v)
    intro w hw
    change φ.X i f w = 0 at hw
    change inner ℂ (φ.X (φ.adj i) (φ.conj f) u) w = 0
    rw [← φ.adjoint,hw,inner_zero_right]
  exact inner_self_eq_zero.mp (h _)

theorem signal {z : ℂ} (hl : localAt φ.X φ.sep z) (i : ι) (f : F)
    (hne : φ.X i f ≠ 0) : (projected (φ.S i)).μ ≠ 0 := by
  rw [LorentzSpectrum.nonzero]
  intro hz
  have h := φ.norm i f
  rw [hz,integral_zero_measure] at h
  exact hne (separating φ hl i f (norm_eq_zero.mp (sq_eq_zero_iff.mp h)))

/-- Vacuum boundary values for the two orderings. The test pairs may
vary as the regulator tends to zero, and need only be eventually
spacelike. The same positive separation smearing occurs in both limits. -/
structure Sample (i : ι) where
  σ : Measure ℝ
  [finite : IsFiniteMeasure σ]
  nonempty : σ ≠ 0
  r : ℝ
  positive : 0 < r
  away : ∀ᵐ x ∂σ, r ≤ x
  f : ℝ → F
  g : ℝ → F
  spacelike : ∀ᶠ t in 𝓝[>] (0:ℝ), φ.sep (f t) (g t)
  u : ℂ
  v : ℂ
  left : Tendsto (fun t => inner ℂ φ.Ω ((φ.X (φ.adj i) (f t) * φ.X i (g t)) φ.Ω))
    (𝓝[>] 0) (𝓝 u)
  right : Tendsto (fun t => inner ℂ φ.Ω ((φ.X i (g t) * φ.X (φ.adj i) (f t)) φ.Ω))
    (𝓝[>] 0) (𝓝 v)
  forward : Tendsto (fun t => ∫ x, W (projected (φ.S i)) t x ∂σ) (𝓝[>] 0) (𝓝 u)
  reverse : Tendsto (fun t => ∫ x, W (projected (φ.T i)) t (-x) ∂σ) (𝓝[>] 0) (𝓝 v)

theorem determined {z : ℂ} (hl : localAt φ.X φ.sep z) (i : ι) (f : F)
    (hne : φ.X i f ≠ 0) (s : Sample φ i) : z = (-1)^n := by
  let := s.finite
  have hu : s.u = z * s.v := by
    refine tendsto_nhds_unique s.left ((s.right.const_mul z).congr' ?_)
    filter_upwards [s.spacelike] with t ht
    rw [hl _ _ _ _ ht,LinearMap.smul_apply,inner_smul_right]
  have hv : s.v = z * s.u := by
    refine tendsto_nhds_unique s.right ((s.left.const_mul z).congr' ?_)
    filter_upwards [s.spacelike] with t ht
    rw [hl _ _ _ _ (φ.symm _ _ ht),LinearMap.smul_apply,inner_smul_right]
  have hn := signal φ hl i f hne
  have h0 : s.u ≠ 0 := by
    intro h
    have hl₀ := s.forward.sub (s.reverse.const_mul (0:ℂ))
    rw [h,zero_mul,sub_zero] at hl₀
    have ha := (criterion (projected (φ.S i)) s.σ s.positive s.away
      (projected (φ.T i)) 0).mp hl₀
    rw [zero_mul,Complex.ofReal_eq_zero] at ha
    exact (SmearedSpin.positive _ _ s.positive s.away s.nonempty hn).ne' ha
  have hs : z*z = 1 := (mul_eq_right₀ h0).mp (by rw [mul_assoc,← hv,← hu])
  have hz : ‖z‖ = 1 := by
    have hh := congrArg norm hs
    rw [norm_mul,norm_one] at hh
    nlinarith [norm_nonneg z]
  have ht := s.forward.sub (s.reverse.const_mul z)
  rw [hu,sub_self] at ht
  have he := (statistics (projected (φ.S i)) s.σ s.positive s.away
    (projected (φ.T i)) hz s.nonempty (Or.inl hn) ht).1
  obtain ⟨k,hk⟩ := φ.rank i
  rwa [LorentzSpectrum.parity,hk,pow_add,pow_mul,neg_one_sq,one_pow,mul_one] at he

theorem wrong_rule (samples : ∀ i, Sample φ i) {z : ℂ} (hl : localAt φ.X φ.sep z)
    (wrong : z ≠ (-1)^n) : ∀ i f, φ.X i f = 0 := by
  intro i f
  by_contra h
  exact wrong (determined φ hl i f h (samples i))

/-- MapID general-spin-statistics. The single conclusion concerns all
component indices and every pair of separated smearings. -/
theorem general_spin_statistics (samples : ∀ i, Sample φ i)
    (nonzero : ∃ i f, φ.X i f ≠ 0) (locality : ∃ z, localAt φ.X φ.sep z) (z : ℂ) :
    localAt φ.X φ.sep z ↔ z = (-1)^n := by
  obtain ⟨i,f,hn⟩ := nonzero
  constructor
  · intro h
    exact determined φ h i f hn (samples i)
  · intro he
    obtain ⟨w,hw⟩ := locality
    rw [he,← determined φ hw i f hn (samples i)]
    exact hw

theorem integer_spin (samples : ∀ i, Sample φ i)
    (nonzero : ∃ i f, φ.X i f ≠ 0) (locality : ∃ z, localAt φ.X φ.sep z)
    (even : Even n) (i j : ι) (f g : F) (h : φ.sep f g) :
    φ.X i f * φ.X j g = φ.X j g * φ.X i f := by
  have h1 := (general_spin_statistics φ samples nonzero locality 1).mpr even.neg_one_pow.symm
  simpa only [one_smul] using h1 i j f g h

theorem half_integer_spin (samples : ∀ i, Sample φ i)
    (nonzero : ∃ i f, φ.X i f ≠ 0) (locality : ∃ z, localAt φ.X φ.sep z)
    (odd : Odd n) (i j : ι) (f g : F) (h : φ.sep f g) :
    φ.X i f * φ.X j g = -(φ.X j g * φ.X i f) := by
  have h1 := (general_spin_statistics φ samples nonzero locality (-1)).mpr odd.neg_one_pow.symm
  simpa only [neg_one_smul] using h1 i j f g h

end
end FromAxioms.InteractingStatistics
