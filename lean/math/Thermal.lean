import math.Unruh
import math.QuantumPinsker

/-!
# Temperature and thermal states

The finite Gibbs weights uniquely maximize entropy at their mean energy.
The stronger energy inequality also holds for quantum states with coherence.
It compares states at fixed energy levels. Applying it to a changing horizon
requires independent physical input.

`gibbs_from_bath` takes the Boltzmann factor as its hypothesis. `gibbs_from_finite_bath`
derives the Gibbs weights from a finite bath model: every joint microstate of system and
bath with the given total energy is equally likely, and the number of bath microstates is
exponential in the bath's energy, which says that the bath's entropy is linear in its energy.

For one boson mode, summing the geometric series gives the mean occupation.
`gibbs_mode_levels` applies `gibbs_from_bath` to write the finite Gibbs weights on the levels
`n ħ ω` as boson weights over their partial sum. Through it, `modeWeight_eq_gibbs_limit` shows
that the weights of the mode are the limit of the finite Gibbs weights, and
`modeMean_eq_gibbs_limit` that the mean is the limit of the finite Gibbs means.
`mode_at_unruh_from_modes` matches the mean with the
mode calculation, with the ratio of the two coefficients taken from the mode.

For finite Gibbs states the KMS boundary shift exchanges two operators.
For the specific correlator on the accelerated worldline, `unruh_kms_relation` shows that
the shift by `ħ / (k T)` sends `s` to `-s`, and `unruh_kms_period` that, the correlator
being even, the shift is a period.
-/

namespace Theory.Thermal

open Real Shannon

noncomputable section

/-- Along any differentiable change of energy at fixed work parameters,
the definition of temperature gives dE = T dS. -/
theorem first_law {S E : ℝ → ℝ} {x T v : ℝ} (ht : 0 < T)
    (hs : HasDerivAt S (1 / T) (E x)) (he : HasDerivAt E v x) :
    HasDerivAt (S ∘ E) (v / T) x ∧ v = T * deriv (S ∘ E) x := by
  have h : HasDerivAt (S ∘ E) (v / T) x := by
    simpa only [div_eq_inv_mul, mul_one] using hs.comp x he
  exact ⟨h, by rw [h.deriv, mul_div_cancel₀ _ ht.ne']⟩

/-- Use the energy coordinate E = Mc² in the black hole formulas. -/
theorem black_hole_first_law (G ℏ c k M : ℝ) (hG : 0 < G) (hh : 0 < ℏ)
    (hc : 0 < c) (hk : 0 < k) (hm : 0 < M) :
    let S := Scales.entropy G ℏ c k
    let T := Scales.temperature G ℏ c k M
    HasDerivAt (fun E => S (E / c ^ 2)) (1 / T) (M * c ^ 2) ∧
      HasDerivAt S (c ^ 2 / T) M ∧ c ^ 2 = T * deriv S M := by
  intro S T
  have ht : 0 < T := by unfold T Scales.temperature; positivity
  have hc2 : c ^ 2 ≠ 0 := by positivity
  have ds : HasDerivAt S (c ^ 2 / T) (M * c ^ 2 / c ^ 2) := by
    rw [mul_div_cancel_right₀ _ hc2]
    exact Scales.first_law G ℏ c k hG hh hc hk M hm
  have de : HasDerivAt (fun E => S (E / c ^ 2)) (1 / T) (M * c ^ 2) := by
    convert! ds.comp (M * c ^ 2) ((hasDerivAt_id' _).div_const (c ^ 2)) using 1
    field_simp
  have dm : HasDerivAt (fun x => x * c ^ 2) (c ^ 2) M := by
    simpa using (hasDerivAt_id' M).mul_const (c ^ 2)
  have law := first_law (E := fun x => x * c ^ 2) ht de dm
  refine ⟨de, ?_⟩
  simpa only [Function.comp_def, mul_div_cancel_right₀ _ hc2] using law

variable {I : Type*} [Fintype I] [Nonempty I]

/-- The partition function counts each level separately, including degeneracies. -/
def partition (E : I → ℝ) (k T : ℝ) := ∑ i, exp (-E i / (k * T))

def gibbs (E : I → ℝ) (k T : ℝ) (i : I) := exp (-E i / (k * T)) / partition E k T

def meanEnergy (E p : I → ℝ) := ∑ i, p i * E i

theorem partition_pos (E : I → ℝ) (k T : ℝ) : 0 < partition E k T :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

theorem gibbs_pos (E : I → ℝ) (k T : ℝ) (i : I) : 0 < gibbs E k T i :=
  div_pos (exp_pos _) (partition_pos E k T)

theorem gibbs_sum (E : I → ℝ) (k T : ℝ) : ∑ i, gibbs E k T i = 1 := by
  unfold gibbs
  rw [← Finset.sum_div]
  exact div_self (partition_pos E k T).ne'

omit [Nonempty I] in
/-- The last step of a bath argument. The hypothesis `bath` says that the log of each weight
is a constant minus `E i / (k T)`. That is the Boltzmann factor itself, so nothing about a
bath is proved here. `gibbs_from_finite_bath` derives the hypothesis from a finite bath
model with equally likely joint microstates. -/
theorem gibbs_from_bath (E w : I → ℝ) (k T b : ℝ) (hw : ∀ i, 0 < w i)
    (bath : ∀ i, log (w i) = b - E i / (k * T)) :
    ∀ i, w i / (∑ j, w j) = gibbs E k T i := by
  have eq (i) : w i = exp b * exp (-E i / (k * T)) := by
    rw [← exp_add, neg_div, ← sub_eq_add_neg, ← bath, exp_log (hw i)]
  intro i
  simp only [eq, ← Finset.mul_sum, gibbs, partition, mul_div_mul_left _ _ (exp_pos b).ne']

private theorem cross_sum (E p : I → ℝ) (k T : ℝ) (sp : ∑ i, p i = 1) :
    ∑ i, p i * log (gibbs E k T i) =
      -meanEnergy E p / (k * T) - log (partition E k T) := by
  simp only [gibbs, log_div (exp_pos _).ne' (partition_pos E k T).ne', log_exp,
    mul_sub, ← mul_div_assoc, mul_neg, Finset.sum_sub_distrib, ← Finset.sum_div,
    Finset.sum_neg_distrib, ← Finset.sum_mul, sp, one_mul, meanEnergy]

/-- The loss from using the wrong weights is exactly the relative entropy
in energy units. This identity does not require all the weights to be positive. -/
theorem classical_gap (E p : I → ℝ) {k T : ℝ} (hk : 0 < k) (ht : 0 < T)
    (sp : ∑ i, p i = 1) :
    let q := gibbs E k T
    meanEnergy E p - meanEnergy E q - T * (shannon k p - shannon k q) =
      k*T * ∑ i, p i * (log (p i) - log (q i)) := by
  intro q
  have eqn (r : I → ℝ) (sr : ∑ i, r i = 1) :
      k * T * (∑ i, r i * log (q i)) =
        -meanEnergy E r - k * T * log (partition E k T) := by
    rw [cross_sum E r k T sr,mul_sub,mul_div_cancel₀ _ (mul_pos hk ht).ne']
  simp only [mul_sub,Finset.sum_sub_distrib,shannon]
  linarith only [eqn p sp,eqn q (gibbs_sum E k T)]

/-- Excess free energy bounds the discrepancy in the probability of
every event, even with degenerate levels. -/
theorem gibbs_stability (E p : I → ℝ) {k T : ℝ} (hk : 0 < k) (ht : 0 < T)
    (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1) :
    let q := gibbs E k T
    2*k*T * ClassicalContinuity.variation p q ^ 2 ≤
      meanEnergy E p - meanEnergy E q - T * (shannon k p - shannon k q) := by
  dsimp only
  rw [classical_gap E p hk ht sp]
  have h := FinitePinsker.pinsker hp (fun i => (gibbs_pos E k T i).le)
    sp (gibbs_sum E k T) (fun i _ => gibbs_pos E k T i)
  linarith only [mul_le_mul_of_nonneg_left h (mul_pos hk ht).le]

/-- For a finite bath initially at Gibbs weights, the entropy gain at fixed
levels costs at least T times that gain in mean energy. Equality is possible
only when the distribution is unchanged. -/
theorem gibbs_energy_bound (E p : I → ℝ) {k T : ℝ} (hk : 0 < k) (ht : 0 < T)
    (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1) :
    let g := gibbs E k T
    T * (shannon k p - shannon k g) ≤ meanEnergy E p - meanEnergy E g ∧
    (T * (shannon k p - shannon k g) = meanEnergy E p - meanEnergy E g ↔ p = g) := by
  intro g
  have h := gibbs_stability E p hk ht hp sp
  change 2*k*T * ClassicalContinuity.variation p g ^ 2 ≤ _ at h
  have pos : 0 < 2*k*T := by positivity
  refine ⟨sub_nonneg.mp ((mul_nonneg pos.le (sq_nonneg _)).trans h),?_,?_⟩
  · intro eq
    apply (ClassicalContinuity.variation_zero_iff sp (gibbs_sum E k T)).mp
    by_contra ne
    exact (mul_pos pos (sq_pos_of_ne_zero ne)).not_ge (h.trans (sub_nonpos.mpr eq.ge))
  · intro eq
    simp [eq]

/-- At their mean energy, Gibbs weights uniquely maximize Shannon entropy. -/
theorem gibbs_max_entropy (E p : I → ℝ) {k T : ℝ} (hk : 0 < k) (ht : 0 < T)
    (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1)
    (he : meanEnergy E p = meanEnergy E (gibbs E k T)) :
    shannon k p ≤ shannon k (gibbs E k T) ∧
    (shannon k p = shannon k (gibbs E k T) ↔ p = gibbs E k T) := by
  obtain ⟨hle, hiff⟩ := gibbs_energy_bound E p hk ht hp sp
  rw [he, sub_self] at hle hiff
  constructor
  · exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hle ht)
  · exact ⟨fun h => hiff.mp (by rw [h, sub_self, mul_zero]), fun h => by rw [h]⟩

/-- Probability of n quanta for a mode whose energy spacing divided by kT is x. It is written
down as the geometric distribution. `modeWeight_eq_gibbs_limit` shows that it is the limit of
the finite Gibbs weights on the levels `0, ε, 2 ε, ...`, and `modeMean_eq_gibbs_limit` does the
same for the mean. -/
def modeWeight (x : ℝ) (n : ℕ) := (1 - exp (-x)) * exp (-x) ^ n

/-- Normalization and mean number from the geometric series. -/
theorem mode_sums {x : ℝ} (hx : 0 < x) :
    HasSum (modeWeight x) 1 ∧
      HasSum (fun n : ℕ => (n : ℝ) * modeWeight x n) (1 / (exp x - 1)) := by
  have hr : exp (-x) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  have hn : ‖exp (-x)‖ < 1 := by rwa [Real.norm_of_nonneg (exp_pos _).le]
  have h0 := (sub_pos.mpr hr).ne'
  constructor
  · have s := (hasSum_geometric_of_lt_one (exp_pos _).le hr).mul_left (1 - exp (-x))
    rw [mul_inv_cancel₀ h0] at s
    exact s
  · have s := (hasSum_coe_mul_geometric_of_norm_lt_one hn).mul_left (1 - exp (-x))
    have e : (1 - exp (-x)) * (exp (-x) / (1 - exp (-x)) ^ 2) = 1 / (exp x - 1) := by
      rw [exp_neg] at h0 ⊢
      have h1 := (exp_pos x).ne'
      have h2 := (sub_pos.mpr (one_lt_exp_iff.mpr hx)).ne'
      field_simp
    rw [e] at s
    simpa only [modeWeight, mul_left_comm (1 - exp (-x))] using s

/-- At the Unruh temperature the mean agrees with the mode calculation,
under the normalization and mixing hypotheses of that calculation. -/
theorem mode_at_unruh (ℏ c k a ω α β : ℝ) (hh : 0 < ℏ) (hc : 0 < c)
    (hk : 0 < k) (ha : 0 < a) (hw : 0 < ω) (h1 : α ^ 2 - β ^ 2 = 1)
    (h2 : β ^ 2 = exp (-(2 * π * (c * ω) / a)) * α ^ 2) :
    let T := Unruh.kmsTemperature ℏ k (2 * π * c / a)
    HasSum (fun n : ℕ => (n : ℝ) * modeWeight (ℏ * ω / (k * T)) n) (β ^ 2) := by
  intro T
  have ht : 0 < T := by unfold T Unruh.kmsTemperature; positivity
  rw [Unruh.planck_at_unruh_temperature ℏ c k a ω α β hh hc hk ha hw h1 h2]
  exact (mode_sums (show 0 < ℏ * ω / (k * T) by positivity)).2

open Matrix

variable [DecidableEq I]

/-- The Gibbs state in the energy basis. -/
def density (E : I → ℝ) (k T : ℝ) : Matrix I I ℂ :=
  diagonal (fun i => (gibbs E k T i : ℂ))

open scoped ComplexOrder

theorem density_state (E : I → ℝ) (k T : ℝ) :
    (density E k T).PosSemidef ∧ (density E k T).trace = 1 := by
  constructor
  · apply Matrix.PosSemidef.diagonal
    intro i
    exact Complex.nonneg_iff.mpr ⟨(gibbs_pos E k T i).le, rfl⟩
  · rw [density, trace_diagonal, ← Complex.ofReal_sum, gibbs_sum, Complex.ofReal_one]

/-- The smallest Gibbs probability governs estimates uniform in the input. -/
def minWeight (E : I → ℝ) (k T : ℝ) :=
  Finset.univ.inf' Finset.univ_nonempty (gibbs E k T)

omit [DecidableEq I] in
theorem minWeight_pos (E : I → ℝ) (k T : ℝ) : 0 < minWeight E k T :=
  (Finset.lt_inf'_iff _).mpr fun i _ => gibbs_pos E k T i

theorem density_floor (E : I → ℝ) (k T : ℝ) :
    (density E k T - minWeight E k T • (1 : Matrix I I ℂ)).PosSemidef := by
  have eq : density E k T - minWeight E k T • (1 : Matrix I I ℂ) =
      diagonal (fun i => ((gibbs E k T i - minWeight E k T : ℝ) : ℂ)) := by
    ext i j
    by_cases e : i = j <;>
      simp [density,e,Complex.real_smul]
  rw [eq]
  exact PosSemidef.diagonal fun i =>
    Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ i)),rfl⟩

omit [DecidableEq I] in
theorem weights_injective {E : I → ℝ} (he : Function.Injective E)
    {k T : ℝ} (hk : 0 < k) (ht : 0 < T) :
    Function.Injective (fun i => (gibbs E k T i : ℂ)) := by
  intro i j e
  have h := Complex.ofReal_injective e
  rw [gibbs,gibbs,div_left_inj' (partition_pos E k T).ne',Real.exp_injective.eq_iff,
    div_left_inj' (mul_pos hk ht).ne',neg_inj] at h
  exact he h

open RelativeEntropy

theorem density_support (E : I → ℝ) (k T : ℝ) {M : Matrix I I ℂ} (hm : M.PosSemidef) :
    Supported M (density E k T) := by
  rw [supported_iff_kernel hm (density_state E k T).1]
  intro v hv
  have eq : v = 0 := by
    funext i
    have e := congrFun hv i
    rw [density,mulVec_diagonal,Pi.zero_apply] at e
    exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast (gibbs_pos E k T i).ne')
  rw [eq,mulVec_zero]

/-- The exact entropy deficit relative to a finite Gibbs state, in nats.
The tested state need not commute with the Hamiltonian. -/
theorem gibbs_divergence (E : I → ℝ) (k T : ℝ) {M : Matrix I I ℂ}
    (hm : M.PosSemidef) (htr : M.trace = 1) :
    relativeEntropy M (density E k T) =
      ↑(meanEnergy E (fun i => (M i i).re) / (k*T) +
        log (partition E k T) - vonNeumann 1 M) := by
  have sp : ∑ i, (M i i).re = 1 := by
    rw [← Complex.re_sum,show ∑ i, M i i = 1 from htr,Complex.one_re]
  have eq : cfc log (density E k T) = diagonal (fun i => (log (gibbs E k T i) : ℂ)) :=
    PureSpectral.on_diagonal (gibbs E k T) log
  have e : (M * cfc log (density E k T)).trace.re =
      -meanEnergy E (fun i => (M i i).re) / (k*T) - log (partition E k T) := by
    rw [eq,← cross_sum _ _ _ _ sp,trace,Complex.re_sum]
    simp only [diag_apply,mul_diagonal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero]
  rw [of_support (density_support E k T hm),EReal.coe_eq_coe_iff,Matrix.mul_sub,
    trace_sub,Complex.sub_re,e,vonNeumann]
  ring

/-- The free-energy gap is exactly kT times the relative entropy.
Temperature and the entropy scale use the same conventions as Shannon's bound. -/
theorem free_energy_gap (E : I → ℝ) {k T : ℝ} (hk : 0 < k) (ht : 0 < T)
    {M : Matrix I I ℂ} (hm : M.PosSemidef) (htr : M.trace = 1) :
    relativeEntropy M (density E k T) =
      ↑((meanEnergy E (fun i => (M i i).re) - meanEnergy E (gibbs E k T) -
        T * (vonNeumann k M - vonNeumann k (density E k T))) / (k*T)) := by
  have t := density_state E k T
  have eq := gibbs_divergence E k T t.1 t.2
  rw [RelativeEntropy.self,← EReal.coe_zero,EReal.coe_eq_coe_iff] at eq
  have mean : meanEnergy E (fun i => (density E k T i i).re) = meanEnergy E (gibbs E k T) := by
    simp [density]
  rw [mean] at eq
  rw [gibbs_divergence E k T hm htr,EReal.coe_eq_coe_iff]
  have z : log (partition E k T) = vonNeumann 1 (density E k T) -
      meanEnergy E (gibbs E k T) / (k*T) := by linarith only [eq]
  rw [z]
  unfold vonNeumann
  field_simp
  ring

/-- The same estimate controls a full quantum state in trace distance.
It detects off-diagonal coherences invisible in an energy measurement. -/
theorem quantum_stability (E : I → ℝ) {k T : ℝ} (hk : 0 < k) (ht : 0 < T)
    {M : Matrix I I ℂ} (hm : M.PosSemidef) (htr : M.trace = 1) :
    2*k*T * TraceDistance.distance hm (density_state E k T).1 ^ 2 ≤
      meanEnergy E (fun i => (M i i).re) - meanEnergy E (gibbs E k T) -
        T * (vonNeumann k M - vonNeumann k (density E k T)) := by
  have h := QuantumPinsker.pinsker hm (density_state E k T).1 htr (density_state E k T).2
  rw [free_energy_gap E hk ht hm htr,EReal.coe_le_coe_iff,le_div_iff₀ (mul_pos hk ht)] at h
  linarith only [h]

/-- Equality in the energy bound determines the entire density matrix,
including its coherences within any degenerate energy subspace. -/
theorem quantum_gibbs (E : I → ℝ) {k T : ℝ} (hk : 0 < k) (ht : 0 < T)
    {M : Matrix I I ℂ} (hm : M.PosSemidef) (htr : M.trace = 1) :
    let gain := T * (vonNeumann k M - vonNeumann k (density E k T))
    let cost := meanEnergy E (fun i => (M i i).re) - meanEnergy E (gibbs E k T)
    gain ≤ cost ∧ (gain = cost ↔ M = density E k T) := by
  intro gain cost
  have t := density_state E k T
  have h := RelativeEntropy.nonneg hm t.1 htr t.2
  have e := RelativeEntropy.eq_zero_iff hm t.1 htr t.2
  rw [free_energy_gap E hk ht hm htr,← EReal.coe_zero,EReal.coe_le_coe_iff,
    le_div_iff₀ (mul_pos hk ht),zero_mul,sub_nonneg] at h
  rw [free_energy_gap E hk ht hm htr,← EReal.coe_zero,EReal.coe_eq_coe_iff,
    div_eq_iff (mul_pos hk ht).ne',zero_mul,sub_eq_zero] at e
  exact ⟨h,eq_comm.trans e⟩

theorem quantum_gibbs_bound (E : I → ℝ) {k T : ℝ} (hk : 0 < k) (ht : 0 < T)
    {M : Matrix I I ℂ} (hm : M.PosSemidef) (htr : M.trace = 1) :
    T * (vonNeumann k M - vonNeumann k (density E k T)) ≤
      meanEnergy E (fun i => (M i i).re) - meanEnergy E (gibbs E k T) :=
  (quantum_gibbs E hk ht hm htr).1


/-- Heisenberg evolution in an energy basis, continued to complex time. -/
def evolve (E : I → ℝ) (ℏ : ℝ) (z : ℂ) (X : Matrix I I ℂ) : Matrix I I ℂ :=
  Matrix.of fun i j => Complex.exp ((E i - E j : ℂ) * z * Complex.I / ℏ) * X i j

omit [Nonempty I] in
private theorem shift (E : I → ℝ) {k T ℏ : ℝ} (hk : 0 < k) (ht : 0 < T) (hh : 0 < ℏ)
    (z : ℂ) (X : Matrix I I ℂ) :
    density E k T * evolve E ℏ (z - (ℏ / (k * T) : ℝ) * Complex.I) X =
      evolve E ℏ z X * density E k T := by
  ext i j
  have he :
      (-E i / (k * T) : ℂ) +
        (E i - E j : ℂ) * (z - (ℏ / (k * T) : ℝ) * Complex.I) * Complex.I / ℏ =
      (E i - E j : ℂ) * z * Complex.I / ℏ + (-E j / (k * T) : ℂ) := by
    have hn : (ℏ : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    have kn : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    have tn : (T : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    push_cast
    field_simp
    linear_combination -(ℏ : ℂ) * (E i - E j : ℂ) * Complex.I_sq
  rw [density, diagonal_mul, Matrix.mul_diagonal]
  simp only [evolve, Matrix.of_apply, gibbs, Complex.ofReal_div, Complex.ofReal_exp,
    Complex.ofReal_neg, Complex.ofReal_mul]
  have he' := congrArg Complex.exp he
  rw [Complex.exp_add, Complex.exp_add] at he'
  push_cast at he'
  linear_combination X i j / (partition E k T : ℂ) * he'

/-- The finite Gibbs KMS boundary identity. Moving back by iℏ/(kT)
exchanges the order of the two operators in the thermal expectation. -/
theorem kms_boundary (E : I → ℝ) {k T ℏ : ℝ} (hk : 0 < k) (ht : 0 < T) (hh : 0 < ℏ)
    (z : ℂ) (X Y : Matrix I I ℂ) :
    let D := density E k T
    D.PosSemidef ∧ D.trace = 1 ∧
    (D * evolve E ℏ (z - (ℏ / (k * T) : ℝ) * Complex.I) X * Y).trace =
      (D * Y * evolve E ℏ z X).trace := by
  intro D
  refine ⟨(density_state E k T).1, (density_state E k T).2, ?_⟩
  rw [shift E hk ht hh, ← trace_mul_cycle]

/-- With `T` the Unruh temperature, the step `ħ / (k T)` back in imaginary time is a period of
the accelerated observer's correlator. The proof rewrites `ħ / (k T)` as `2 π c / a` and uses
`Unruh.vacuumOnWorldline_kms` and evenness. It restates the periodicity of that function.
That swapping the two field insertions sends `s` to `-s` is not proved here. With that
reading, `unruh_kms_relation` is the KMS relation of `kms_boundary`. -/
theorem unruh_kms_period (ℏ c k a : ℝ) (hh : 0 < ℏ) (hc : 0 < c) (hk : 0 < k)
    (ha : 0 < a) (s : ℂ) :
    let T := Unruh.kmsTemperature ℏ k (2 * π * c / a)
    Unruh.vacuumOnWorldline c a (s - (ℏ / (k * T) : ℝ) * Complex.I) =
      Unruh.vacuumOnWorldline c a s := by
  intro T
  have eq : ℏ / (k * T) = 2 * π * c / a := by
    unfold T Unruh.kmsTemperature
    have hπ := Real.pi_pos
    field_simp
  rw [eq, Unruh.vacuumOnWorldline_kms c a hc.ne' ha.ne', Unruh.vacuumOnWorldline_neg]

/-! ## A finite bath

The system has levels `i` with energies `E i`. The bath has finitely many microstates `b`
with energies `EB b`. Joint microstates whose energies add up to `Etot` are accessible, and
each of them is equally likely.
-/

omit [Nonempty I] in
/-- The number of bath microstates that leave the system at level `i` with total energy
`Etot`. -/
def bathCount {B : Type*} [Fintype B] (E : I → ℝ) (EB : B → ℝ) (Etot : ℝ) (i : I) : ℕ :=
  (Finset.univ.filter fun b => E i + EB b = Etot).card

omit [Nonempty I] in
/-- The joint microstates of system and bath with total energy `Etot`. -/
def accessible {B : Type*} [Fintype B] (E : I → ℝ) (EB : B → ℝ) (Etot : ℝ) :
    Finset (I × B) :=
  Finset.univ.filter fun p => E p.1 + EB p.2 = Etot

omit [Nonempty I] in
/-- The probability of level `i` when every accessible joint microstate is equally likely. -/
def marginal {B : Type*} [Fintype B] (E : I → ℝ) (EB : B → ℝ) (Etot : ℝ) (i : I) : ℝ :=
  ((accessible E EB Etot).filter fun p : I × B => p.1 = i).card / (accessible E EB Etot).card

omit [Nonempty I] in
/-- The accessible joint microstates with the system at level `i` are counted by the bath. -/
theorem card_level {B : Type*} [Fintype B] (E : I → ℝ) (EB : B → ℝ) (Etot : ℝ) (i : I) :
    ((accessible E EB Etot).filter fun p : I × B => p.1 = i).card
      = bathCount E EB Etot i := by
  classical
  unfold accessible bathCount
  rw [Finset.filter_filter]
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [← hp.2]
    exact hp.1
  · intro p hp q hq he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    exact Prod.ext (hp.2.trans hq.2.symm) he
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact ⟨(i, b), by simp [hb], rfl⟩

omit [Nonempty I] in
/-- The accessible joint microstates, counted level by level. -/
theorem card_accessible {B : Type*} [Fintype B] (E : I → ℝ) (EB : B → ℝ) (Etot : ℝ) :
    (accessible E EB Etot).card = ∑ i, bathCount E EB Etot i := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : I × B => p.1)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  exact Finset.sum_congr rfl fun i _ => card_level E EB Etot i

omit [Nonempty I] in
/-- **Gibbs weights from a finite bath.** Let every accessible joint microstate be equally
likely. Suppose the number of bath microstates at the bath energy `Etot - E i` is
`exp (s₀ + (Etot - E i) / (k T))`. That is, the bath's entropy `k log (count)` is linear in its
energy with slope `1 / T`. Then the probability of each level is its Gibbs weight. -/
theorem gibbs_from_finite_bath {B : Type*} [Fintype B] (E : I → ℝ) (EB : B → ℝ)
    (Etot k T s₀ : ℝ)
    (hbath : ∀ i, (bathCount E EB Etot i : ℝ) = exp (s₀ + (Etot - E i) / (k * T))) (i : I) :
    marginal E EB Etot i = gibbs E k T i := by
  have hw : ∀ i, 0 < (bathCount E EB Etot i : ℝ) := fun i => by rw [hbath]; exact exp_pos _
  have h := gibbs_from_bath E (fun i => (bathCount E EB Etot i : ℝ)) k T
    (s₀ + Etot / (k * T)) hw (fun i => by rw [hbath, log_exp]; ring) i
  rw [← h, marginal, card_level, card_accessible]
  push_cast
  rfl

/-- The assumptions of `gibbs_from_finite_bath` can be met, with two levels of different
energy. -/
theorem finite_bath_example :
    bathCount ![(0 : ℝ), 1] ![(1 : ℝ), 1, 0] 1 0 = 2 ∧
      bathCount ![(0 : ℝ), 1] ![(1 : ℝ), 1, 0] 1 1 = 1 ∧
      ∀ i, (bathCount ![(0 : ℝ), 1] ![(1 : ℝ), 1, 0] 1 i : ℝ)
        = exp (0 + (1 - ![(0 : ℝ), 1] i) / (1 * (1 / log 2))) := by
  have h0 : bathCount ![(0 : ℝ), 1] ![(1 : ℝ), 1, 0] 1 0 = 2 := by
    unfold bathCount
    rw [Finset.card_filter, Fin.sum_univ_three]
    norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have h1 : bathCount ![(0 : ℝ), 1] ![(1 : ℝ), 1, 0] 1 1 = 1 := by
    unfold bathCount
    rw [Finset.card_filter, Fin.sum_univ_three]
    norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  refine ⟨h0, h1, fun i => ?_⟩
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, h0]
    rw [zero_add, sub_zero, one_mul, one_div_one_div, exp_log two_pos]
    norm_num
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, h1]
    norm_num

/-! ## The boson mode as a limit of Gibbs states -/

/-- **The Gibbs weights of a truncated mode.** On the levels `0, ε, 2 ε, ..., N ε` of one mode,
the Gibbs weight of the level `m ε` is the boson weight `modeWeight (ε / (k T)) m` divided by
the total boson weight of the kept levels. The proof applies `gibbs_from_bath`: the log of each
boson weight is affine in the energy, with slope `-1 / (k T)`. -/
theorem gibbs_mode_levels (ε k T : ℝ) (hx : 0 < ε / (k * T)) (N : ℕ) (m : Fin (N + 1)) :
    gibbs (fun m : Fin (N + 1) => (m : ℝ) * ε) k T m = modeWeight (ε / (k * T)) m /
      ∑ j ∈ Finset.range (N + 1), modeWeight (ε / (k * T)) j := by
  have hr : 0 < 1 - exp (-(ε / (k * T))) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
  have hw : ∀ j : Fin (N + 1), 0 < modeWeight (ε / (k * T)) j :=
    fun j => mul_pos hr (pow_pos (exp_pos _) _)
  have bath : ∀ j : Fin (N + 1), log (modeWeight (ε / (k * T)) j) =
      log (1 - exp (-(ε / (k * T)))) - (j : ℝ) * ε / (k * T) := by
    intro j
    rw [modeWeight, log_mul hr.ne' (pow_pos (exp_pos _) _).ne', log_pow, log_exp]
    ring
  rw [← gibbs_from_bath _ (fun j : Fin (N + 1) => modeWeight (ε / (k * T)) j) k T _ hw bath m,
    Fin.sum_univ_eq_sum_range (fun j => modeWeight (ε / (k * T)) j)]

/-- **The boson weights are Gibbs weights.** Take the first `n + N + 1` levels `0, ε, 2 ε, ...`
of a mode, with `ε = ħ ω`. As `N` grows, the finite Gibbs weight of the level `n ε` tends to
`modeWeight (ε / (k T)) n`. -/
theorem modeWeight_eq_gibbs_limit (ε k T : ℝ) (hx : 0 < ε / (k * T)) (n : ℕ) :
    Filter.Tendsto
      (fun N : ℕ => gibbs (fun m : Fin (n + N + 1) => (m : ℝ) * ε) k T ⟨n, by omega⟩)
      Filter.atTop (nhds (modeWeight (ε / (k * T)) n)) := by
  have z := (mode_sums hx).1.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat (n + 1))
  have l := (tendsto_const_nhds (x := modeWeight (ε / (k * T)) n)).div z one_ne_zero
  rw [div_one] at l
  refine l.congr fun N => ?_
  rw [gibbs_mode_levels ε k T hx, Pi.div_apply, Function.comp_apply,
    show N + (n + 1) = n + N + 1 by omega]

/-- **The Bose mean is a Gibbs mean.** Take the first `N + 1` levels `0, ε, 2 ε, ..., N ε` of a
mode, with `ε = ħ ω`. As `N` grows, the mean number of quanta in the finite Gibbs state tends
to `1 / (exp (ε / (k T)) - 1)`, the mean of `mode_sums`. -/
theorem modeMean_eq_gibbs_limit (ε k T : ℝ) (hx : 0 < ε / (k * T)) :
    Filter.Tendsto
      (fun N : ℕ => ∑ m : Fin (N + 1),
        (m : ℝ) * gibbs (fun m : Fin (N + 1) => (m : ℝ) * ε) k T m)
      Filter.atTop (nhds (1 / (exp (ε / (k * T)) - 1))) := by
  obtain ⟨h1, h2⟩ := mode_sums hx
  have hN := Filter.tendsto_add_atTop_nat 1
  have h := (h2.tendsto_sum_nat.comp hN).div (h1.tendsto_sum_nat.comp hN) one_ne_zero
  rw [div_one] at h
  refine h.congr fun N => ?_
  simp only [gibbs_mode_levels ε k T hx, Pi.div_apply, Function.comp_apply]
  rw [Fin.sum_univ_eq_sum_range (fun j => (j : ℝ) * (modeWeight (ε / (k * T)) j /
      ∑ i ∈ Finset.range (N + 1), modeWeight (ε / (k * T)) i)), Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The hypothesis of the three theorems above can hold: a spacing equal to `k T`. -/
example : 0 < (1 : ℝ) / (1 * 1) := by norm_num

/-- At the Unruh temperature the mean number agrees with the mode calculation, with the
ratio of the two coefficients taken from the mode itself. -/
theorem mode_at_unruh_from_modes (ℏ c k a ω x N : ℝ) (hh : 0 < ℏ) (hc : 0 < c)
    (hk : 0 < k) (ha : 0 < a) (hw : 0 < ω) (hx : 0 < x)
    (hnorm : (N * ‖((x : ℝ) : ℂ) ^ (Complex.I * ((c * ω / a : ℝ) : ℂ))‖) ^ 2
      - (N * ‖((-x : ℝ) : ℂ) ^ (Complex.I * ((c * ω / a : ℝ) : ℂ))‖) ^ 2 = 1) :
    let T := Unruh.kmsTemperature ℏ k (2 * π * c / a)
    HasSum (fun n : ℕ => (n : ℝ) * modeWeight (ℏ * ω / (k * T)) n)
      ((N * ‖((-x : ℝ) : ℂ) ^ (Complex.I * ((c * ω / a : ℝ) : ℂ))‖) ^ 2) := by
  have h2 : (N * ‖((-x : ℝ) : ℂ) ^ (Complex.I * ((c * ω / a : ℝ) : ℂ))‖) ^ 2
      = exp (-(2 * π * (c * ω) / a))
        * (N * ‖((x : ℝ) : ℂ) ^ (Complex.I * ((c * ω / a : ℝ) : ℂ))‖) ^ 2 := by
    rw [mul_pow, mul_pow, Unruh.mode_weight_ratio x _ hx,
      show 2 * π * (c * ω / a) = 2 * π * (c * ω) / a by ring]
    ring
  exact mode_at_unruh ℏ c k a ω _ _ hh hc hk ha hw hnorm h2

/-- **The KMS relation for the accelerated observer.** With `T` the Unruh temperature, the step
`ħ / (k T)` back in imaginary time turns the accelerated observer's correlator at `s` into
its value at `-s`. Reading `s ↦ -s` as the swap of the two field insertions, as for a state
that does not change in time, this is the KMS relation of `kms_boundary`. That reading is
not proved here. -/
theorem unruh_kms_relation (ℏ c k a : ℝ) (hh : 0 < ℏ) (hc : 0 < c) (hk : 0 < k)
    (ha : 0 < a) (s : ℂ) :
    let T := Unruh.kmsTemperature ℏ k (2 * π * c / a)
    Unruh.vacuumOnWorldline c a (s - (ℏ / (k * T) : ℝ) * Complex.I) =
      Unruh.vacuumOnWorldline c a (-s) := by
  intro T
  have eq : ℏ / (k * T) = 2 * π * c / a := by
    unfold T Unruh.kmsTemperature
    have hπ := Real.pi_pos
    field_simp
  rw [eq, Unruh.vacuumOnWorldline_kms c a hc.ne' ha.ne']

end

end Theory.Thermal
