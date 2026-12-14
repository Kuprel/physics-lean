import FromAxioms.Unruh
import FromAxioms.Shannon

/-!
# Temperature and thermal states

The finite Gibbs weights uniquely maximize entropy at their mean energy.
The stronger energy inequality also holds for quantum states with coherence.
It compares states at fixed energy levels. Applying it to a changing horizon
requires independent physical input.

For one boson mode, summing the geometric series gives the mean occupation.
For finite Gibbs states the KMS boundary shift exchanges two operators.
The specific even correlator on the accelerated worldline has a period.
-/

namespace FromAxioms.Thermal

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
/-- Assume a weakly coupled bath with equal weights for the accessible joint
microstates. For each level, the log of its available bath weight is affine
in the energy taken from the bath, with slope -1/(kT). -/
theorem gibbs_from_bath (E w : I → ℝ) (k T b : ℝ) (hw : ∀ i, 0 < w i)
    (bath : ∀ i, log (w i) = b - E i / (k * T)) :
    ∀ i, w i / (∑ j, w j) = gibbs E k T i := by
  have eq (i) : w i = exp b * exp (-E i / (k * T)) := by
    rw [← exp_add, neg_div, ← sub_eq_add_neg, ← bath, exp_log (hw i)]
  intro i
  simp only [eq, ← Finset.mul_sum, gibbs, partition, mul_div_mul_left _ _ (exp_pos b).ne']

private theorem strict_log {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hne : x ≠ y) :
    x * log y < x * log x + y - x := by
  rcases hx.eq_or_lt with h|h
  · simpa [← h] using hy
  have h1 : y / x ≠ 1 := by
    rw [ne_eq, div_eq_iff h.ne', one_mul]
    exact Ne.symm hne
  have h2 := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos hy h) h1) h
  rw [log_div hy.ne' h.ne', mul_sub, mul_sub, mul_div_cancel₀ _ h.ne'] at h2
  linarith

omit [Nonempty I] in
private theorem strict_sum {p q : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1) (hne : p ≠ q) :
    ∑ i, p i * log (q i) < ∑ i, p i * log (p i) := by
  have h : ∑ i, p i * log (q i) < ∑ i, (p i * log (p i) + q i - p i) := by
    apply Finset.sum_lt_sum
    · intro i _
      by_cases he : p i = q i
      · rw [he]
        exact le_of_eq (by ring)
      exact (strict_log (hp i) (hq i) he).le
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      exact ⟨i, Finset.mem_univ i, strict_log (hp i) (hq i) hi⟩
  simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, sp, sq, add_sub_cancel_right] using h

private theorem cross_sum (E p : I → ℝ) (k T : ℝ) (sp : ∑ i, p i = 1) :
    ∑ i, p i * log (gibbs E k T i) =
      -meanEnergy E p / (k * T) - log (partition E k T) := by
  simp only [gibbs, log_div (exp_pos _).ne' (partition_pos E k T).ne', log_exp,
    mul_sub, ← mul_div_assoc, mul_neg, Finset.sum_sub_distrib, ← Finset.sum_div,
    Finset.sum_neg_distrib, ← Finset.sum_mul, sp, one_mul, meanEnergy]

/-- For a finite bath initially at Gibbs weights, the entropy gain at fixed
levels costs at least T times that gain in mean energy. Equality is possible
only when the distribution is unchanged. -/
theorem gibbs_energy_bound (E p : I → ℝ) {k T : ℝ} (hk : 0 < k) (ht : 0 < T)
    (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1) :
    let g := gibbs E k T
    T * (shannon k p - shannon k g) ≤ meanEnergy E p - meanEnergy E g ∧
    (T * (shannon k p - shannon k g) = meanEnergy E p - meanEnergy E g ↔ p = g) := by
  intro g
  by_cases eq : p = g
  · simp [eq]
  have hkt := mul_pos hk ht
  have hs := gibbs_sum E k T
  have eqn (r : I → ℝ) (sr : ∑ i, r i = 1) :
      k * T * (∑ i, r i * log (g i)) =
        -meanEnergy E r - k * T * log (partition E k T) := by
    rw [cross_sum E r k T sr, mul_sub, mul_div_cancel₀ _ hkt.ne']
  have hl := mul_lt_mul_of_pos_left (strict_sum hp (gibbs_pos E k T) sp hs eq) hkt
  rw [eqn p sp] at hl
  have lt : T * (shannon k p - shannon k g) < meanEnergy E p - meanEnergy E g := by
    unfold shannon
    linarith only [hl, eqn g hs]
  exact ⟨lt.le, iff_of_false lt.ne eq⟩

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

/-- Probability of n quanta for a mode whose energy spacing divided by kT is x. -/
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

/-- At fixed energy levels, starting from the Gibbs state, an arbitrary
quantum state obeys the same energy bound, even with off-diagonal entries. -/
theorem quantum_gibbs_bound (E : I → ℝ) {k T : ℝ} (hk : 0 < k) (ht : 0 < T)
    {M : Matrix I I ℂ} (hm : M.PosSemidef) (htr : M.trace = 1) :
    T * (vonNeumann k M - vonNeumann k (density E k T)) ≤
      meanEnergy E (fun i => (M i i).re) - meanEnergy E (gibbs E k T) := by
  let p := fun i => (M i i).re
  have hp : ∀ i, 0 ≤ p i := fun i => (RCLike.nonneg_iff.mp (hm.diag_nonneg (i := i))).1
  have sp : ∑ i, p i = 1 := by
    change ∑ i, (M i i).re = 1
    rw [← Complex.re_sum, show ∑ i, M i i = 1 from htr, Complex.one_re]
  have h := (vonNeumann_eq_diag_iff k hk (density_state E k T).1).mpr
    (by simp only [density, diagonal_apply_eq])
  simp only [density, diagonal_apply_eq, Complex.ofReal_re] at h
  rw [show vonNeumann k (density E k T) = shannon k (gibbs E k T) from h]
  exact le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub (vonNeumann_le_diag k hk hm) le_rfl) ht.le)
    (gibbs_energy_bound E p hk ht hp sp).1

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

/-- If exchanging the two insertions sends s to -s and the correlator is even,
the KMS boundary shift is a period. The Unruh correlator has both properties. -/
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

end

end FromAxioms.Thermal
