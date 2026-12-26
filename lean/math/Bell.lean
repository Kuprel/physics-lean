import Mathlib
import math.Irreducible

/-!
# Step 5: two bits

Step 5 of the page puts two bits together and tests them with the CHSH game.

* `chsh_deterministic`, `chsh_local_hidden_variables`: if the outcomes are fixed in advance by
  shared hidden data, the CHSH number is at most 2.
* `corr_eq`: for the singlet state of two qubits the correlation is `-cos (a - b)`.
* `singlet_entangled`: the singlet is not a product of one real vector for each bit.
  `singlet_entangled_complex` says the same for complex vectors. `Locc.singlet_not_separable`
  shows more: no mixture of product states is the singlet.
* `chsh_quantum`, `two_lt`: the singlet reaches `2√2`, which is more than 2.
* `tsirelson_bound`, `tsirelson_lower_bound`: for yes-or-no measurements on two sides that
  commute, the CHSH operator lies between `-2√2` and `2√2` (Mathlib's `tsirelson_inequality`,
  restated, and the same with two signs flipped). `Locc.tsirelson_state` turns this into the
  bound `|tr(ρ S)| ≤ 2√2` for every density matrix `ρ` of a pair.
* `entangling_dynamics`, `entangling_dynamics_maximal`: a reversible interaction, continuous in
  time, takes the product state `00` through a family of entangled states. At `t = π/4` the
  state is maximally entangled: each qubit alone is in the state `1/2` times the identity.
-/

namespace Theory.Bell

open Matrix

noncomputable section

/-! ### The classical bound -/

/-- CHSH with fixed answers. If each of the four answers is `+1` or `-1`, the CHSH combination
is exactly `2` in size. No assignment of answers does better. -/
theorem chsh_deterministic (a a' b b' : ℝ) (ha : a = 1 ∨ a = -1) (ha' : a' = 1 ∨ a' = -1)
    (hb : b = 1 ∨ b = -1) (hb' : b' = 1 ∨ b' = -1) :
    |a * b + a * b' + a' * b - a' * b'| = 2 := by
  rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl <;>
    rcases hb with rfl | rfl <;> rcases hb' with rfl | rfl <;> norm_num

/-- The CHSH combination of four numbers of size at most one has size at most two. -/
private lemma chsh_pointwise (a a' b b' : ℝ) (ha : |a| ≤ 1) (ha' : |a'| ≤ 1)
    (hb : |b| ≤ 1) (hb' : |b'| ≤ 1) : |a * b + a * b' + a' * b - a' * b'| ≤ 2 := by
  have h1 : |a * (b + b')| ≤ |b + b'| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ha
  have h2 : |a' * (b - b')| ≤ |b - b'| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ha'
  have h3 : |b + b'| + |b - b'| ≤ 2 := by
    obtain ⟨hb1, hb2⟩ := abs_le.mp hb
    obtain ⟨hb1', hb2'⟩ := abs_le.mp hb'
    rcases abs_cases (b + b') with ⟨h, _⟩ | ⟨h, _⟩ <;>
      rcases abs_cases (b - b') with ⟨h', _⟩ | ⟨h', _⟩ <;> linarith
  have h4 : a * b + a * b' + a' * b - a' * b' = a * (b + b') + a' * (b - b') := by ring
  calc |a * b + a * b' + a' * b - a' * b'| = |a * (b + b') + a' * (b - b')| := by rw [h4]
    _ ≤ |a * (b + b')| + |a' * (b - b')| := abs_add_le _ _
    _ ≤ 2 := by linarith

/-- The CHSH bound for hidden variables. Suppose the two parties share hidden data `l`, drawn
with any probability law `μ`, and each answer is a function of the party's own setting and the
hidden data, with size at most one. Then the CHSH combination of the four average products is at
most `2`. This is Bell's theorem, the page's limit for pre-set answers. -/
theorem chsh_local_hidden_variables {Λ : Type*} [MeasurableSpace Λ]
    (μ : MeasureTheory.Measure Λ) [MeasureTheory.IsProbabilityMeasure μ]
    (A A' B B' : Λ → ℝ)
    (hA : Measurable A) (hA' : Measurable A') (hB : Measurable B) (hB' : Measurable B')
    (hA1 : ∀ l, |A l| ≤ 1) (hA'1 : ∀ l, |A' l| ≤ 1)
    (hB1 : ∀ l, |B l| ≤ 1) (hB'1 : ∀ l, |B' l| ≤ 1) :
    |∫ l, A l * B l ∂μ + ∫ l, A l * B' l ∂μ + ∫ l, A' l * B l ∂μ - ∫ l, A' l * B' l ∂μ| ≤ 2 := by
  have hint : ∀ f g : Λ → ℝ, Measurable f → Measurable g → (∀ l, |f l| ≤ 1) →
      (∀ l, |g l| ≤ 1) → MeasureTheory.Integrable (fun l => f l * g l) μ := by
    intro f g hf hg hf1 hg1
    refine MeasureTheory.Integrable.of_bound (hf.mul hg).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun l => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_one₀ (hf1 l) (abs_nonneg _) (hg1 l)
  have i1 : MeasureTheory.Integrable (fun l => A l * B l) μ := hint A B hA hB hA1 hB1
  have i2 : MeasureTheory.Integrable (fun l => A l * B' l) μ := hint A B' hA hB' hA1 hB'1
  have i3 : MeasureTheory.Integrable (fun l => A' l * B l) μ := hint A' B hA' hB hA'1 hB1
  have i4 : MeasureTheory.Integrable (fun l => A' l * B' l) μ := hint A' B' hA' hB' hA'1 hB'1
  have i12 : MeasureTheory.Integrable (fun l => A l * B l + A l * B' l) μ := i1.add i2
  have i123 : MeasureTheory.Integrable (fun l => A l * B l + A l * B' l + A' l * B l) μ :=
    i12.add i3
  have hsum : ∫ l, (A l * B l + A l * B' l + A' l * B l - A' l * B' l) ∂μ
      = ∫ l, A l * B l ∂μ + ∫ l, A l * B' l ∂μ + ∫ l, A' l * B l ∂μ
        - ∫ l, A' l * B' l ∂μ := by
    rw [MeasureTheory.integral_sub i123 i4, MeasureTheory.integral_add i12 i3,
      MeasureTheory.integral_add i1 i2]
  rw [← hsum]
  have hbound := MeasureTheory.norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun l => A l * B l + A l * B' l + A' l * B l - A' l * B' l) (C := 2)
    (Filter.Eventually.of_forall fun l => by
      rw [Real.norm_eq_abs]
      exact chsh_pointwise _ _ _ _ (hA1 l) (hA'1 l) (hB1 l) (hB'1 l))
  rw [Real.norm_eq_abs, MeasureTheory.probReal_univ, mul_one] at hbound
  exact hbound

/-! ### The singlet -/

/-- A yes-or-no measurement on one qubit. Its direction lies at the angle `θ` in the plane of
the Z and X axes. Its matrix is `cos θ · Z + sin θ · X`, which is real. -/
def obs (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, Real.sin θ; Real.sin θ, -Real.cos θ]

/-- The measurement squares to one. So its two readings are `+1` and `-1`. -/
theorem obs_sq (θ : ℝ) : obs θ * obs θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [obs, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith [Real.sin_sq_add_cos_sq θ]

/-- The singlet state of two qubits, `01 - 10`, not normalized. -/
def singlet : Fin 2 × Fin 2 → ℝ := fun p =>
  if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0

/-- The average product of the two readings when the first qubit of a singlet is measured at
angle `a` and the second at angle `b`. -/
def corr (a b : ℝ) : ℝ :=
  (∑ i, ∑ j, singlet i * (Matrix.kroneckerMap (· * ·) (obs a) (obs b)) i j * singlet j)
    / (∑ i, singlet i * singlet i)

/-- For the singlet the correlation is minus the cosine of the angle between the two
measurement directions. -/
theorem corr_eq (a b : ℝ) : corr a b = -Real.cos (a - b) := by
  simp [corr, singlet, Fintype.sum_prod_type, Fin.sum_univ_two, obs, Real.cos_sub]
  ring

/-- The singlet is entangled. It cannot be made by giving each qubit a state of its own. The
vectors here are real. `singlet_entangled_complex` allows complex ones, and
`Locc.singlet_not_separable` rules out mixtures of product states as well. -/
theorem singlet_entangled : ¬ ∃ u v : Fin 2 → ℝ, ∀ i j, singlet (i, j) = u i * v j := by
  rintro ⟨u, v, h⟩
  have h00 : (0 : ℝ) = u 0 * v 0 := by simpa [singlet] using h 0 0
  have h01 : (1 : ℝ) = u 0 * v 1 := by simpa [singlet] using h 0 1
  have h10 : (-1 : ℝ) = u 1 * v 0 := by simpa [singlet] using h 1 0
  rcases mul_eq_zero.mp h00.symm with h0 | h0
  · rw [h0, zero_mul] at h01
    exact one_ne_zero h01
  · rw [h0, mul_zero] at h10
    exact one_ne_zero (neg_eq_zero.mp h10)

/-- The singlet is entangled, with complex amplitudes allowed. No pair of complex vectors `u`
and `v` gives `singlet (i, j) = u i * v j`. -/
theorem singlet_entangled_complex :
    ¬ ∃ u v : Fin 2 → ℂ, ∀ i j, (singlet (i, j) : ℂ) = u i * v j := by
  rintro ⟨u, v, h⟩
  have h00 : (0 : ℂ) = u 0 * v 0 := by simpa [singlet] using h 0 0
  have h01 : (1 : ℂ) = u 0 * v 1 := by simpa [singlet] using h 0 1
  have h10 : (-1 : ℂ) = u 1 * v 0 := by simpa [singlet] using h 1 0
  rcases mul_eq_zero.mp h00.symm with h0 | h0
  · rw [h0, zero_mul] at h01
    exact one_ne_zero h01
  · rw [h0, mul_zero] at h10
    exact one_ne_zero (neg_eq_zero.mp h10)

/-- The quantum value of the CHSH combination. With the settings `0` and `π/2` on one side and
`π/4` and `-π/4` on the other, the singlet gives `-2√2`. -/
theorem chsh_quantum :
    corr 0 (Real.pi / 4) + corr 0 (-(Real.pi / 4)) + corr (Real.pi / 2) (Real.pi / 4)
      - corr (Real.pi / 2) (-(Real.pi / 4)) = -2 * √2 := by
  have h1 : (0 : ℝ) - Real.pi / 4 = -(Real.pi / 4) := by ring
  have h2 : (0 : ℝ) - -(Real.pi / 4) = Real.pi / 4 := by ring
  have h3 : Real.pi / 2 - Real.pi / 4 = Real.pi / 4 := by ring
  have h4 : Real.pi / 2 - -(Real.pi / 4) = Real.pi / 2 + Real.pi / 4 := by ring
  rw [corr_eq, corr_eq, corr_eq, corr_eq, h1, h2, h3, h4, Real.cos_neg, Real.cos_add,
    Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four, Real.sin_pi_div_four]
  ring

/-- `2√2` is more than `2`. With `chsh_quantum` this says quantum theory breaks the bound of
`chsh_local_hidden_variables`. -/
theorem two_lt : (2 : ℝ) < 2 * √2 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

/-! ### The quantum bound -/

/-- `√2` cubed is `2√2`. -/
theorem sqrt_two_cubed : (√2 : ℝ) ^ 3 = 2 * √2 := by
  have h : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc (√2 : ℝ) ^ 3 = (√2) ^ 2 * √2 := by ring
    _ = 2 * √2 := by rw [h]

/-- Tsirelson's bound, restated from Mathlib's `tsirelson_inequality`. Take any quantum setting.
Each of the four measurements is self-adjoint and squares to one, and each measurement of the
first party commutes with each measurement of the second. Then the CHSH operator is at most
`2√2` times the identity, in the order of a star-ordered ring. This is one side of an operator
inequality. `tsirelson_lower_bound` gives the other side, and `Locc.tsirelson_state` takes the
average in a density matrix: `|tr(ρ S)| ≤ 2√2`. So no quantum state beats the size of the value
in `chsh_quantum`. This is the top of the page's CHSH meter. -/
theorem tsirelson_bound {R : Type*} [Ring R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    [Algebra ℝ R] [IsOrderedModule ℝ R] [StarModule ℝ R] (A₀ A₁ B₀ B₁ : R)
    (T : IsCHSHTuple A₀ A₁ B₀ B₁) :
    A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁ ≤ (2 * √2) • (1 : R) := by
  have h := tsirelson_inequality A₀ A₁ B₀ B₁ T
  rwa [sqrt_two_cubed] at h

/-- **Tsirelson's bound from below.** Under the same hypotheses the CHSH operator is at least
`-2√2` times the identity. The proof applies `tsirelson_bound` with `B₀` and `B₁` negated. -/
theorem tsirelson_lower_bound {R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [Algebra ℝ R] [IsOrderedModule ℝ R] [StarModule ℝ R] (A₀ A₁ B₀ B₁ : R)
    (T : IsCHSHTuple A₀ A₁ B₀ B₁) :
    -((2 * √2) • (1 : R)) ≤ A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁ := by
  have T' : IsCHSHTuple A₀ A₁ (-B₀) (-B₁) :=
    { A₀_inv := T.A₀_inv
      A₁_inv := T.A₁_inv
      B₀_inv := by rw [neg_sq]; exact T.B₀_inv
      B₁_inv := by rw [neg_sq]; exact T.B₁_inv
      A₀_sa := T.A₀_sa
      A₁_sa := T.A₁_sa
      B₀_sa := by rw [star_neg, T.B₀_sa]
      B₁_sa := by rw [star_neg, T.B₁_sa]
      A₀B₀_commutes := by rw [mul_neg, neg_mul, T.A₀B₀_commutes]
      A₀B₁_commutes := by rw [mul_neg, neg_mul, T.A₀B₁_commutes]
      A₁B₀_commutes := by rw [mul_neg, neg_mul, T.A₁B₀_commutes]
      A₁B₁_commutes := by rw [mul_neg, neg_mul, T.A₁B₁_commutes] }
  have h := tsirelson_bound A₀ A₁ (-B₀) (-B₁) T'
  have e : A₀ * -B₀ + A₀ * -B₁ + A₁ * -B₀ - A₁ * -B₁
      = -(A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁) := by noncomm_ring
  rw [e] at h
  exact neg_le.mpr h

/-! ### A reversible interaction that entangles -/

/-- The Pauli matrix `σx`, with complex entries. -/
def σx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- `σx` is its own inverse. -/
theorem σx_mul_self : σx * σx = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σx]

/-- `σx` is Hermitian. -/
theorem σx_conjTranspose : σxᴴ = σx := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σx]

/-- The interaction `σx ⊗ σx` between two qubits. -/
def XX : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.kroneckerMap (· * ·) σx σx

/-- The interaction `σx ⊗ σx` is its own inverse. -/
theorem XX_mul_self : XX * XX = 1 := by
  unfold XX
  rw [← Matrix.mul_kronecker_mul, σx_mul_self, Matrix.one_kronecker_one]

/-- The interaction `σx ⊗ σx` is Hermitian. So it can serve as the Hamiltonian of the pair. -/
theorem XX_conjTranspose : XXᴴ = XX := by
  unfold XX
  rw [Matrix.conjTranspose_kronecker, σx_conjTranspose]

/-- Combinations of `1` and `σx ⊗ σx` multiply like numbers `a - b ε` with `ε² = 1`. -/
private lemma comb_mul (a b c d : ℂ) :
    (a • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) - b • XX) * (c • 1 - d • XX)
      = (a * c + b * d) • 1 - (a * d + b * c) • XX := by
  have h := XX_mul_self
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h]
  module

/-- The conjugate transpose of a combination of `1` and `σx ⊗ σx`. -/
private lemma comb_conjTranspose (a b : ℂ) :
    (a • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) - b • XX)ᴴ
      = star a • 1 - star b • XX := by
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, XX_conjTranspose]

/-- The reversible changes that the interaction `σx ⊗ σx` produces when it runs for a
time `t`: `cos t - i sin t (σx ⊗ σx)`. -/
def V (t : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (Real.cos t : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    - ((Real.sin t : ℂ) * Complex.I) • XX

/-- At time zero the interaction has done nothing. -/
theorem V_zero : V 0 = 1 := by
  simp [V]

/-- Each `V t` is unitary. The interaction is a reversible change of the pair. -/
theorem V_unitary (t : ℝ) : (V t)ᴴ * V t = 1 := by
  have hcs : (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq t
  have h1 : star (Real.cos t : ℂ) * (Real.cos t : ℂ)
      + star ((Real.sin t : ℂ) * Complex.I) * ((Real.sin t : ℂ) * Complex.I) = 1 := by
    simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
    linear_combination hcs - (Real.sin t : ℂ) ^ 2 * Complex.I_sq
  have h2 : star (Real.cos t : ℂ) * ((Real.sin t : ℂ) * Complex.I)
      + star ((Real.sin t : ℂ) * Complex.I) * (Real.cos t : ℂ) = 0 := by
    simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  unfold V
  rw [comb_conjTranspose, comb_mul, h1, h2, one_smul, zero_smul, sub_zero]

/-- Running the interaction for the time `s + t` is the same as running it for `t` and then
for `s`. So the changes compose like time. That they also depend continuously on `t` is
`V_continuous`. -/
theorem V_add (s t : ℝ) : V (s + t) = V s * V t := by
  have e1 : ((Real.cos (s + t) : ℝ) : ℂ) = (Real.cos s : ℂ) * (Real.cos t : ℂ)
      + ((Real.sin s : ℂ) * Complex.I) * ((Real.sin t : ℂ) * Complex.I) := by
    rw [Real.cos_add]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul]
    linear_combination (-(Real.sin s : ℂ) * (Real.sin t : ℂ)) * Complex.I_sq
  have e2 : ((Real.sin (s + t) : ℝ) : ℂ) * Complex.I
      = (Real.cos s : ℂ) * ((Real.sin t : ℂ) * Complex.I)
        + ((Real.sin s : ℂ) * Complex.I) * (Real.cos t : ℂ) := by
    rw [Real.sin_add]
    simp only [Complex.ofReal_add, Complex.ofReal_mul]
    ring
  unfold V
  rw [comb_mul, e1, e2]

/-- The changes `V t` depend continuously on the time `t`. -/
theorem V_continuous : Continuous V := by
  unfold V
  exact ((Complex.continuous_ofReal.comp Real.continuous_cos).smul continuous_const).sub
    (((Complex.continuous_ofReal.comp Real.continuous_sin).mul continuous_const).smul
      continuous_const)

/-- The top left entry of the first column of `V t`. -/
private lemma V_00 (t : ℝ) : V t (0, 0) (0, 0) = (Real.cos t : ℂ) := by
  simp [V, XX, σx]

/-- The bottom entry of the first column of `V t`. -/
private lemma V_11 (t : ℝ) : V t (1, 1) (0, 0) = -((Real.sin t : ℂ) * Complex.I) := by
  simp [V, XX, σx]

/-- An entry of the first column of `V t` that vanishes. -/
private lemma V_01 (t : ℝ) : V t (0, 1) (0, 0) = 0 := by
  simp [V, XX, σx]

/-- Applying `V t` to the basis state `00` reads off the first column of `V t`. -/
private lemma V_col (t : ℝ) (p : Fin 2 × Fin 2) :
    (V t).mulVec (Pi.single (0, 0) 1) p = V t p (0, 0) := by
  rw [Matrix.mulVec_single_one, Matrix.col_apply]

/-- The state that the interaction makes from the product state `00` in the time `t`. It is
`cos t · 00 - i sin t · 11`. It starts at `00` and reaches `11`, up to a phase, at `t = π/2`. -/
theorem V_state (t : ℝ) :
    (V t).mulVec (Pi.single (0, 0) 1)
      = fun p : Fin 2 × Fin 2 => if p = (0, 0) then (Real.cos t : ℂ)
          else if p = (1, 1) then -((Real.sin t : ℂ) * Complex.I) else 0 := by
  funext p
  rw [V_col]
  obtain ⟨i, j⟩ := p
  fin_cases i <;> fin_cases j <;> simp [V, XX, σx]

/-- At every time `t` with `sin t * cos t ≠ 0` the interaction has turned the product state `00`
into an entangled state. That state is not a product of one state for each qubit. -/
theorem V_entangles (t : ℝ) (ht : Real.sin t * Real.cos t ≠ 0) :
    ¬ ∃ u v : Fin 2 → ℂ, ∀ i j, (V t).mulVec (Pi.single (0, 0) 1) (i, j) = u i * v j := by
  rintro ⟨u, v, h⟩
  have h00 := h 0 0
  have h11 := h 1 1
  have h01 := h 0 1
  rw [V_col, V_00] at h00
  rw [V_col, V_11] at h11
  rw [V_col, V_01] at h01
  have key : (Real.cos t : ℂ) * (-((Real.sin t : ℂ) * Complex.I)) = 0 := by
    rw [h00, h11]
    calc u 0 * v 0 * (u 1 * v 1) = u 0 * v 1 * (u 1 * v 0) := by ring
      _ = 0 := by rw [← h01, zero_mul]
  apply ht
  rcases mul_eq_zero.mp key with hc | hs
  · have hc' : Real.cos t = 0 := by exact_mod_cast hc
    rw [hc', mul_zero]
  · have hs' : (Real.sin t : ℂ) = 0 := by
      rcases mul_eq_zero.mp (neg_eq_zero.mp hs) with h' | h'
      · exact h'
      · exact absurd h' Complex.I_ne_zero
    have hs'' : Real.sin t = 0 := by exact_mod_cast hs'
    rw [hs'', zero_mul]

/-- A reversible interaction makes entanglement. There is a family `U t` of unitary matrices on
two qubits that starts at the identity and composes like time. At every time `t` with
`sin t * cos t ≠ 0` it has turned the product state `00` into a state that is not a product.
The family used is `V t = cos t - i sin t (σx ⊗ σx)`. This statement does not include that the
family is continuous, nor how entangled the state gets. `entangling_dynamics_maximal` adds both:
the family is continuous, and at `t = π/4` the state is maximally entangled. -/
theorem entangling_dynamics :
    ∃ U : ℝ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      U 0 = 1 ∧ (∀ t, (U t)ᴴ * U t = 1) ∧ (∀ s t, U (s + t) = U s * U t) ∧
      ∀ t, Real.sin t * Real.cos t ≠ 0 →
        ¬ ∃ u v : Fin 2 → ℂ, ∀ i j, (U t).mulVec (Pi.single (0, 0) 1) (i, j) = u i * v j :=
  ⟨V, V_zero, V_unitary, V_add, V_entangles⟩

/-- Alice's reduced state of a vector `ψ` of two qubits: `ρ_A = tr_B |ψ⟩⟨ψ|`, with entries
`∑ j, ψ (i, j) * conj (ψ (i', j))`. -/
def reducedA (ψ : Fin 2 × Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i i' => ∑ j, ψ (i, j) * star (ψ (i', j))

/-- At `t = π/4` the interaction has made a maximally entangled state from `00`: Alice's reduced
state is `1/2` times the identity, so her qubit alone is completely random. -/
theorem V_quarter_maximal :
    reducedA ((V (Real.pi / 4)).mulVec (Pi.single (0, 0) 1)) = (1 / 2 : ℂ) • 1 := by
  have h2 : (√2 / 2 : ℝ) * (√2 / 2) = 1 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [V_state, Real.cos_pi_div_four, Real.sin_pi_div_four]
  generalize (√2 / 2 : ℝ) = c at h2 ⊢
  ext i i'
  fin_cases i <;> fin_cases i' <;>
    simp [reducedA, Fin.sum_univ_two, Complex.ext_iff] <;> nlinarith [h2]

/-- **A continuous interaction dials a product state to a maximally entangled one.** The family
`U t` of unitary matrices on two qubits is continuous in `t`, starts at the identity and
composes like time. At every time with `sin t * cos t ≠ 0` it has turned the product state `00`
into a state that is not a product, and at `t = π/4` Alice's reduced state is `1/2` times the
identity. This is what Step 5 of the page means by dialing a pair from a product state to a
fully entangled one. -/
theorem entangling_dynamics_maximal :
    ∃ U : ℝ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, Continuous U ∧
      U 0 = 1 ∧ (∀ t, (U t)ᴴ * U t = 1) ∧ (∀ s t, U (s + t) = U s * U t) ∧
      (∀ t, Real.sin t * Real.cos t ≠ 0 →
        ¬ ∃ u v : Fin 2 → ℂ, ∀ i j, (U t).mulVec (Pi.single (0, 0) 1) (i, j) = u i * v j) ∧
      reducedA ((U (Real.pi / 4)).mulVec (Pi.single (0, 0) 1)) = (1 / 2 : ℂ) • 1 :=
  ⟨V, V_continuous, V_zero, V_unitary, V_add, V_entangles, V_quarter_maximal⟩

end

end Theory.Bell
