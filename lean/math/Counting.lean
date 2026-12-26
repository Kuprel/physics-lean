import Mathlib
import math.Composite

/-!
# Step 3: counting fixes the dimension

`K N` is the count of numbers needed to fix the state of a system with `N` levels.
The count includes one extra number for the overall normalization.

* local tomography (local tomography) says the count multiplies when two systems are joined:
  `K (a * b) = K a * K b`.
* the subspace conditions (subspaces) says a system with more levels needs more numbers: `K` is strictly increasing.

The main theorem `counting_power_law` shows that then `K N = N ^ r` for a whole number `r ≥ 1`.
So the ball of a bit has `d = 2 ^ r - 1` dimensions: 1, 3, 7, 15, and so on.

The file also checks the four theories of the page's figure (classical, complex, real and
quaternionic) against the two conditions, and it proves two small facts used in the text.
`real_hermitian_count` and `quaternion_hermitian_count` derive the real and quaternionic
formulas as the real dimensions of the Hermitian matrices. `hermitian_counts` compares
them with the complex count `Composite.hermitian_count`.

Nothing here says which exponent nature picks, and the count alone does not pick complex
numbers: classical probability (`r = 1`) passes it too (`four_theories`). Among the three
quantum theories of the figure it keeps only the complex one; classical probability is ruled
out by pure-state reachability (a continuous flip of the poles), not by the count.

That `r = 2` is the one that survives is checked in other files:
`ThreeDimensions.three_of_counting` reads `d = 3, r = 2` off the count once `2 ≤ d ≤ 3`, and
`Turns.bit_has_three_dimensions` proves `d = 3` for a ball-shaped bit and a pair of such bits.
`SphereRecovery.turns_from_transitivity` supplies the required turns on the sphere.
`BitCoords.exists_coord_chart` gives the chart onto the ball, and
`QubitFromModel.model_meets_pair_hypotheses` supplies the hypotheses for the pair.
-/

namespace Theory.Counting

/-! ## First consequences of the two conditions -/

/-- A system with one level needs exactly one number, the normalization. -/
lemma K_one {K : ℕ → ℕ} (hmul : ∀ a b, 1 ≤ a → 1 ≤ b → K (a * b) = K a * K b)
    (hmono : ∀ a b, 1 ≤ a → a < b → K a < K b) : K 1 = 1 := by
  have h1 : K 1 = K 1 * K 1 := by
    have := hmul 1 1 le_rfl le_rfl
    rwa [Nat.mul_one] at this
  have h2 : K 1 < K 2 := hmono 1 2 le_rfl (by norm_num)
  have h3 : K 2 = K 2 * K 1 := by
    have := hmul 2 1 (by norm_num) le_rfl
    rwa [Nat.mul_one] at this
  rcases Nat.eq_zero_or_pos (K 1) with h0 | hpos
  · rw [h0, Nat.mul_zero] at h3
    omega
  · have h4 : K 1 * 1 = K 1 * K 1 := by rw [Nat.mul_one]; exact h1
    exact (Nat.eq_of_mul_eq_mul_left hpos h4).symm

/-- The count never goes down when levels are added. -/
lemma K_mono {K : ℕ → ℕ} (hmono : ∀ a b, 1 ≤ a → a < b → K a < K b)
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) : K a ≤ K b := by
  rcases Nat.eq_or_lt_of_le hab with h | h
  · rw [h]
  · exact (hmono a b ha h).le

/-- Joining `b` copies of a system raises its count to the power `b`. -/
lemma K_pow {K : ℕ → ℕ} (hmul : ∀ a b, 1 ≤ a → 1 ≤ b → K (a * b) = K a * K b)
    (hK1 : K 1 = 1) (n : ℕ) (hn : 1 ≤ n) : ∀ b : ℕ, K (n ^ b) = K n ^ b := by
  intro b
  induction b with
  | zero => simp [hK1]
  | succ b ih => rw [pow_succ, hmul (n ^ b) n (Nat.pow_pos hn) hn, ih, pow_succ]

/-! ## Part A: the count is a power law with a real exponent -/

/-- A squeeze argument on real numbers. If, for every `b`, the multiples `b * x` and `b * x'`
fall in matching slots of the grids `L * ℕ` and `L' * ℕ`, then `x / L = x' / L'`. -/
lemma ratio_eq_of_sandwich (L L' x x' : ℝ) (hL : 0 < L) (hL' : 0 < L')
    (h : ∀ b : ℕ, 1 ≤ b → ∃ a : ℕ, (a : ℝ) * L ≤ b * x ∧ (b : ℝ) * x < (a + 1) * L ∧
      (a : ℝ) * L' ≤ b * x' ∧ (b : ℝ) * x' < (a + 1) * L') :
    x' * L = x * L' := by
  by_contra hne
  have hd : 0 < |x' * L - x * L'| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨b, hb⟩ := exists_nat_gt (L * L' / |x' * L - x * L'|)
  have hpos : 0 < L * L' / |x' * L - x * L'| := div_pos (mul_pos hL hL') hd
  have hb0 : (0 : ℝ) < b := lt_trans hpos hb
  have hb1 : 1 ≤ b := Nat.succ_le_of_lt (Nat.cast_pos.mp hb0)
  obtain ⟨a, r1, r2, r3, r4⟩ := h b hb1
  have e1 := mul_le_mul_of_nonneg_right r1 hL'.le
  have e2 := mul_lt_mul_of_pos_right r2 hL'
  have e3 := mul_le_mul_of_nonneg_right r3 hL.le
  have e4 := mul_lt_mul_of_pos_right r4 hL
  have hbound : (b : ℝ) * |x' * L - x * L'| < L * L' := by
    rcases abs_cases (x' * L - x * L') with ⟨habs, _⟩ | ⟨habs, _⟩
    · rw [habs]; linarith
    · rw [habs]; linarith
  rw [div_lt_iff₀ hd] at hb
  linarith

/-- The logarithm of the count is proportional to the logarithm of the number of levels. -/
lemma log_K_mul {K : ℕ → ℕ} (hmul : ∀ a b, 1 ≤ a → 1 ≤ b → K (a * b) = K a * K b)
    (hmono : ∀ a b, 1 ≤ a → a < b → K a < K b) (n : ℕ) (hn : 2 ≤ n) :
    Real.log (K n) * Real.log 2 = Real.log n * Real.log (K 2) := by
  have hK1 := K_one hmul hmono
  have hK2 : 2 ≤ K 2 := by
    have := hmono 1 2 le_rfl (by norm_num)
    omega
  have hKn : 2 ≤ K n := le_trans hK2 (K_mono hmono 2 n (by norm_num) hn)
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK2r : (1 : ℝ) < K 2 := by exact_mod_cast (by omega : 1 < K 2)
  have hL' : 0 < Real.log (K 2) := Real.log_pos hK2r
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hK2pos : (0 : ℝ) < K 2 := by linarith
  have hKnpos : (0 : ℝ) < K n := by exact_mod_cast (by omega : 0 < K n)
  refine ratio_eq_of_sandwich (Real.log 2) (Real.log (K 2)) (Real.log n) (Real.log (K n))
    hL hL' ?_
  intro b _
  have hnb : n ^ b ≠ 0 := (Nat.pow_pos (by omega)).ne'
  have h1 : 2 ^ Nat.log 2 (n ^ b) ≤ n ^ b := Nat.pow_log_le_self 2 hnb
  have h2 : n ^ b < 2 ^ (Nat.log 2 (n ^ b) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  generalize Nat.log 2 (n ^ b) = a at h1 h2
  have h3 : K 2 ^ a ≤ K n ^ b := by
    rw [← K_pow hmul hK1 2 (by norm_num) a, ← K_pow hmul hK1 n (by omega) b]
    exact K_mono hmono _ _ (Nat.pow_pos (by norm_num)) h1
  have h4 : K n ^ b < K 2 ^ (a + 1) := by
    rw [← K_pow hmul hK1 2 (by norm_num) (a + 1), ← K_pow hmul hK1 n (by omega) b]
    exact hmono _ _ (Nat.pow_pos (by omega)) h2
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · have h : (2 : ℝ) ^ a ≤ (n : ℝ) ^ b := by exact_mod_cast h1
    have := Real.log_le_log (pow_pos h2pos a) h
    rwa [Real.log_pow, Real.log_pow] at this
  · have h : (n : ℝ) ^ b < (2 : ℝ) ^ (a + 1) := by exact_mod_cast h2
    have := Real.log_lt_log (pow_pos hnpos b) h
    rw [Real.log_pow, Real.log_pow] at this
    push_cast at this
    exact this
  · have h : (K 2 : ℝ) ^ a ≤ (K n : ℝ) ^ b := by exact_mod_cast h3
    have := Real.log_le_log (pow_pos hK2pos a) h
    rwa [Real.log_pow, Real.log_pow] at this
  · have h : (K n : ℝ) ^ b < (K 2 : ℝ) ^ (a + 1) := by exact_mod_cast h4
    have := Real.log_lt_log (pow_pos hKnpos b) h
    rw [Real.log_pow, Real.log_pow] at this
    push_cast at this
    exact this

/-! ## Part B: a power law with whole-number values has a whole-number exponent -/

/-- The `j`-th forward difference of a function: `f (x + 1) - f x`, repeated `j` times. -/
def fdiff : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f => f
  | j + 1, f => fun x => fdiff j f (x + 1) - fdiff j f x

lemma fdiff_zero (f : ℝ → ℝ) : fdiff 0 f = f := rfl

lemma fdiff_succ (j : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    fdiff (j + 1) f x = fdiff j f (x + 1) - fdiff j f x := rfl

/-- Differences of whole numbers are whole numbers. -/
lemma fdiff_int (f : ℝ → ℝ) (hf : ∀ n : ℕ, 1 ≤ n → ∃ z : ℤ, f n = z) :
    ∀ (j n : ℕ), 1 ≤ n → ∃ z : ℤ, fdiff j f n = z := by
  intro j
  induction j with
  | zero => intro n hn; exact hf n hn
  | succ j ih =>
    intro n hn
    obtain ⟨z1, h1⟩ := ih (n + 1) (by omega)
    obtain ⟨z2, h2⟩ := ih n hn
    refine ⟨z1 - z2, ?_⟩
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n
    rw [fdiff_succ, ← hcast, h1, h2]
    exact (Int.cast_sub z1 z2).symm

/-- The derivative of a difference of `x ^ α` is `α` times the same difference of
`x ^ (α - 1)`. -/
lemma hasDerivAt_fdiff_rpow (j : ℕ) : ∀ (α y : ℝ), 0 < y →
    HasDerivAt (fdiff j (fun x : ℝ => x ^ α)) (α * fdiff j (fun x : ℝ => x ^ (α - 1)) y) y := by
  induction j with
  | zero =>
    intro α y hy
    exact Real.hasDerivAt_rpow_const (Or.inl hy.ne')
  | succ j ih =>
    intro α y hy
    have h1 := (ih α (y + 1) (by linarith)).comp_add_const y 1
    have h2 := ih α y hy
    have h3 : HasDerivAt (fdiff (j + 1) (fun x : ℝ => x ^ α))
        (α * fdiff j (fun x : ℝ => x ^ (α - 1)) (y + 1)
          - α * fdiff j (fun x : ℝ => x ^ (α - 1)) y) y := h1.sub h2
    convert h3 using 1
    rw [fdiff_succ]
    ring

/-- A mean value theorem for repeated differences of `x ^ α`: the `j`-th difference at `x`
equals the `j`-th derivative at some point between `x` and `x + j`. -/
lemma fdiff_rpow_mean (j : ℕ) : ∀ (α x : ℝ), 0 < x →
    ∃ ξ : ℝ, x ≤ ξ ∧ ξ ≤ x + j ∧
      fdiff j (fun t : ℝ => t ^ α) x = (∏ i ∈ Finset.range j, (α - i)) * ξ ^ (α - j) := by
  induction j with
  | zero =>
    intro α x _
    exact ⟨x, le_rfl, by simp, by simp [fdiff_zero]⟩
  | succ j ih =>
    intro α x hx
    have hderiv : ∀ y ∈ Set.Ioo x (x + 1), HasDerivAt (fdiff j (fun t : ℝ => t ^ α))
        (α * fdiff j (fun t : ℝ => t ^ (α - 1)) y) y := fun y hy =>
      hasDerivAt_fdiff_rpow j α y (lt_trans hx hy.1)
    have hcont : ContinuousOn (fdiff j (fun t : ℝ => t ^ α)) (Set.Icc x (x + 1)) := fun y hy =>
      (hasDerivAt_fdiff_rpow j α y (lt_of_lt_of_le hx hy.1)).continuousAt.continuousWithinAt
    obtain ⟨η, hη, hηeq⟩ := exists_hasDerivAt_eq_slope (fdiff j (fun t : ℝ => t ^ α))
      (fun y => α * fdiff j (fun t : ℝ => t ^ (α - 1)) y) (by linarith : x < x + 1) hcont hderiv
    simp only [add_sub_cancel_left, div_one] at hηeq
    obtain ⟨ξ, hξ1, hξ2, hξeq⟩ := ih (α - 1) η (lt_trans hx hη.1)
    refine ⟨ξ, le_trans hη.1.le hξ1, ?_, ?_⟩
    · have := hη.2
      push_cast
      linarith
    · have hprod : ∏ i ∈ Finset.range j, (α - 1 - (i : ℝ))
          = ∏ i ∈ Finset.range j, (α - ((i + 1 : ℕ) : ℝ)) :=
        Finset.prod_congr rfl (fun i _ => by push_cast; ring)
      have hexp : α - 1 - (j : ℝ) = α - ((j + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [fdiff_succ, ← hηeq, hξeq, Finset.prod_range_succ', hprod, hexp]
      push_cast
      ring

/-- If `n ^ α` is a whole number for every whole number `n ≥ 1`, then `α` is itself a whole
number. This is the step "N ^ r has to be a whole number for every N, which forces r itself
to be a whole number". -/
theorem exponent_is_natural (α : ℝ)
    (hint : ∀ n : ℕ, 1 ≤ n → ∃ z : ℤ, (n : ℝ) ^ α = z) : ∃ r : ℕ, α = r := by
  obtain ⟨k, hk⟩ := exists_nat_gt α
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∏ i ∈ Finset.range k, (α - (i : ℝ)) := ⟨_, rfl⟩
  have hpos : 0 < (k : ℝ) - α := by linarith
  have htend : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ ((k : ℝ) - α)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hpos).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn1, hn2⟩ :=
    ((htend.eventually_gt_atTop |P|).and (Filter.eventually_ge_atTop 1)).exists
  have hn1' : |P| < (n : ℝ) ^ ((k : ℝ) - α) := hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn2
  obtain ⟨ξ, hξ1, _, hξeq⟩ := fdiff_rpow_mean k α n hnpos
  rw [← hP] at hξeq
  obtain ⟨z, hz⟩ := fdiff_int (fun t : ℝ => t ^ α) hint k n hn2
  have hξpos : 0 < ξ := lt_of_lt_of_le hnpos hξ1
  have hneg : α - (k : ℝ) ≤ 0 := by linarith
  have hle : ξ ^ (α - (k : ℝ)) ≤ (n : ℝ) ^ (α - (k : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hnpos hξ1 hneg
  have hinv : (n : ℝ) ^ (α - (k : ℝ)) = ((n : ℝ) ^ ((k : ℝ) - α))⁻¹ := by
    rw [← Real.rpow_neg hnpos.le, neg_sub]
  have hnk : 0 < (n : ℝ) ^ ((k : ℝ) - α) := Real.rpow_pos_of_pos hnpos _
  have hsmall : |P * ξ ^ (α - (k : ℝ))| < 1 := by
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hξpos _)]
    calc |P| * ξ ^ (α - (k : ℝ)) ≤ |P| * (n : ℝ) ^ (α - (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hle (abs_nonneg P)
      _ = |P| / (n : ℝ) ^ ((k : ℝ) - α) := by rw [hinv, div_eq_mul_inv]
      _ < 1 := (div_lt_one hnk).mpr hn1'
  have hz0 : z = 0 := by
    have h1 : |(z : ℝ)| < 1 := by rw [← hz, hξeq]; exact hsmall
    have h2 : |z| < 1 := by exact_mod_cast h1
    exact Int.abs_lt_one_iff.mp h2
  have hP0 : P = 0 := by
    have h3 : P * ξ ^ (α - (k : ℝ)) = 0 := by rw [← hξeq, hz, hz0]; simp
    rcases mul_eq_zero.mp h3 with h | h
    · exact h
    · exact absurd h (Real.rpow_pos_of_pos hξpos _).ne'
  rw [hP] at hP0
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hP0
  exact ⟨i, by linarith⟩

/-! ## The main theorem -/

/-- **Counting fixes the dimension.** Let `K N` be the count of numbers that fix the state of
a system with `N` levels. Suppose the count multiplies when systems are joined (local tomography) and grows
with the number of levels (the subspace conditions). Then `K N = N ^ r` for one whole number `r ≥ 1`. -/
theorem counting_power_law (K : ℕ → ℕ)
    (hmul : ∀ a b, 1 ≤ a → 1 ≤ b → K (a * b) = K a * K b)
    (hmono : ∀ a b, 1 ≤ a → a < b → K a < K b) :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ n, 1 ≤ n → K n = n ^ r := by
  have hK1 := K_one hmul hmono
  have hK2 : 2 ≤ K 2 := by
    have := hmono 1 2 le_rfl (by norm_num)
    omega
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = Real.log (K 2) / Real.log 2 := ⟨_, rfl⟩
  have hrpow : ∀ n : ℕ, 1 ≤ n → (K n : ℝ) = (n : ℝ) ^ α := by
    intro n hn
    rcases Nat.lt_or_ge n 2 with h | h
    · have h1 : n = 1 := by omega
      subst h1
      simp [hK1]
    · have hkey := log_K_mul hmul hmono n h
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hKn : 2 ≤ K n := le_trans hK2 (K_mono hmono 2 n (by norm_num) h)
      have hKnpos : (0 : ℝ) < K n := by exact_mod_cast (by omega : 0 < K n)
      have hexp : Real.log n * α = Real.log (K n) := by
        rw [hα]
        field_simp
        linarith
      rw [Real.rpow_def_of_pos hnpos, hexp, Real.exp_log hKnpos]
  obtain ⟨r, hr⟩ := exponent_is_natural α
    (fun n hn => ⟨(K n : ℤ), by rw [← hrpow n hn]; simp⟩)
  refine ⟨r, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos r with h0 | h
    · exfalso
      have h2 := hrpow 2 (by norm_num)
      rw [hr, h0] at h2
      have h3 : (K 2 : ℝ) = 1 := by simpa using h2
      have h4 : K 2 = 1 := by exact_mod_cast h3
      omega
    · exact h
  · intro n hn
    have h1 := hrpow n hn
    rw [hr, Real.rpow_natCast] at h1
    exact_mod_cast h1

/-! ## What it means for the bit -/

/-- The count for a bit is a power of two. -/
theorem K_two_eq_pow (K : ℕ → ℕ)
    (hmul : ∀ a b, 1 ≤ a → 1 ≤ b → K (a * b) = K a * K b)
    (hmono : ∀ a b, 1 ≤ a → a < b → K a < K b) :
    ∃ r : ℕ, 1 ≤ r ∧ K 2 = 2 ^ r := by
  obtain ⟨r, hr, h⟩ := counting_power_law K hmul hmono
  exact ⟨r, hr, h 2 (by norm_num)⟩

/-- **The bit's ball can only have 1, 3, 7, 15, ... dimensions.** If the ball of a bit has `d`
dimensions, its count is `K 2 = d + 1`. Then `d + 1 = 2 ^ r`, so `d = 2 ^ r - 1`, for a whole
number `r ≥ 1`. -/
theorem bit_dimension (K : ℕ → ℕ)
    (hmul : ∀ a b, 1 ≤ a → 1 ≤ b → K (a * b) = K a * K b)
    (hmono : ∀ a b, 1 ≤ a → a < b → K a < K b) (d : ℕ) (hd : K 2 = d + 1) :
    ∃ r : ℕ, 1 ≤ r ∧ d + 1 = 2 ^ r ∧ d = 2 ^ r - 1 := by
  obtain ⟨r, hr, h⟩ := K_two_eq_pow K hmul hmono
  refine ⟨r, hr, ?_, ?_⟩
  · omega
  · omega

/-- The first three allowed dimensions: `r = 1, 2, 3` give `d = 1, 3, 7`. -/
theorem bit_dimension_cases : 2 ^ 1 - 1 = 1 ∧ 2 ^ 2 - 1 = 3 ∧ 2 ^ 3 - 1 = 7 := by
  decide

/-! ## The four theories of the figure -/

/-- local tomography as a statement about counts: joining two systems multiplies the count. -/
def CountMultiplies (K : ℕ → ℕ) : Prop := ∀ a b, 1 ≤ a → 1 ≤ b → K (a * b) = K a * K b

/-- the subspace conditions as a statement about counts: more levels need more numbers. -/
def CountIncreases (K : ℕ → ℕ) : Prop := ∀ a b, 1 ≤ a → a < b → K a < K b

/-- Classical probability: a state of `N` levels is `N` numbers. -/
def Kclassical (N : ℕ) : ℕ := N

/-- Quantum theory over the complex numbers: a state of `N` levels is `N ^ 2` numbers. -/
def Kcomplex (N : ℕ) : ℕ := N ^ 2

/-- Quantum theory over the real numbers: a state of `N` levels is `N (N + 1) / 2` numbers. -/
def Kreal (N : ℕ) : ℕ := N * (N + 1) / 2

/-- Quantum theory over the quaternions: a state of `N` levels is `N (2 N - 1)` numbers. -/
def Kquaternion (N : ℕ) : ℕ := N * (2 * N - 1)

/-- Classical probability passes the count: its counts multiply. -/
theorem classical_multiplies : CountMultiplies Kclassical := fun _ _ _ _ => rfl

/-- Classical probability passes the count: its counts increase. -/
theorem classical_increases : CountIncreases Kclassical := fun _ _ _ h => h

/-- Complex quantum theory passes the count: its counts multiply. -/
theorem complex_multiplies : CountMultiplies Kcomplex := fun a b _ _ => mul_pow a b 2

/-- Complex quantum theory passes the count: its counts increase. -/
theorem complex_increases : CountIncreases Kcomplex := fun _ _ _ h =>
  Nat.pow_lt_pow_left h (by norm_num)

/-- Real quantum theory has increasing counts. -/
theorem real_increases : CountIncreases Kreal := by
  intro a b _ hab
  have h1 : (a + 1) * (a + 2) ≤ b * (b + 1) := Nat.mul_le_mul hab (by omega)
  have h2 : (a + 1) * (a + 2) = a * (a + 1) + 2 * a + 2 := by ring
  have h : a * (a + 1) + 2 ≤ b * (b + 1) := by omega
  show a * (a + 1) / 2 < b * (b + 1) / 2
  omega

/-- **Real quantum theory fails local tomography.** Two real bits need 10 numbers, and 3 times 3 is 9. -/
theorem real_not_multiplies : ¬ CountMultiplies Kreal := by
  intro h
  have h22 := h 2 2 (by norm_num) (by norm_num)
  revert h22
  decide

/-- The failing instance for real quantum theory, in numbers. -/
theorem real_counts : Kreal 2 = 3 ∧ Kreal 4 = 10 := by decide

/-- Quaternionic quantum theory has increasing counts. -/
theorem quaternion_increases : CountIncreases Kquaternion := by
  intro a b ha hab
  have h : 2 * a - 1 < 2 * b - 1 := by omega
  exact Nat.mul_lt_mul'' hab h

/-- **Quaternionic quantum theory fails local tomography.** Two quaternionic bits need 28 numbers, and
6 times 6 is 36. -/
theorem quaternion_not_multiplies : ¬ CountMultiplies Kquaternion := by
  intro h
  have h22 := h 2 2 (by norm_num) (by norm_num)
  revert h22
  decide

/-- The failing instance for quaternionic quantum theory, in numbers. -/
theorem quaternion_counts : Kquaternion 2 = 6 ∧ Kquaternion 4 = 28 := by decide

/-- The power law, read on the two theories that pass: classical probability is `r = 1`
and complex quantum theory is `r = 2`. -/
theorem classical_and_complex_exponents :
    (∀ N, Kclassical N = N ^ 1) ∧ (∀ N, Kcomplex N = N ^ 2) :=
  ⟨fun N => (pow_one N).symm, fun _ => rfl⟩

/-- **The four theories against the count.** The counts of classical probability and of complex
quantum theory multiply when systems are joined. Those of real and of quaternionic quantum
theory do not. So the count rules out real and quaternionic quantum theory, and keeps both
classical probability and complex quantum theory. -/
theorem four_theories :
    CountMultiplies Kclassical ∧ CountMultiplies Kcomplex ∧
      ¬ CountMultiplies Kreal ∧ ¬ CountMultiplies Kquaternion :=
  ⟨classical_multiplies, complex_multiplies, real_not_multiplies, quaternion_not_multiplies⟩

/-! ## Hermitian counts for the three division algebras -/

section HermitianCounts

/-- Entries strictly above the diagonal of an `N` by `N` matrix. -/
abbrev Upper (N : ℕ) := {p : Fin N × Fin N // p.1 < p.2}

/-- The upper triangle, column by column. -/
def upperSigma (N : ℕ) : Upper N ≃ (j : Fin N) × {i : Fin N // i < j} where
  toFun p := ⟨p.1.2, ⟨p.1.1, p.2⟩⟩
  invFun s := ⟨(s.2.1, s.1), s.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The entries above `j` are `0, ..., j - 1`. -/
lemma card_below {N : ℕ} (j : Fin N) : Fintype.card {i : Fin N // i < j} = j.val :=
  Fintype.card_fin_lt_of_le (Nat.le_of_lt j.isLt)

/-- There are `N (N - 1) / 2` entries strictly above the diagonal. -/
lemma card_upper (N : ℕ) : Fintype.card (Upper N) = N * (N - 1) / 2 := by
  rw [Fintype.card_congr (upperSigma N), Fintype.card_sigma]
  simp_rw [card_below]
  rw [Fin.sum_univ_eq_sum_range (fun n => n) N, Finset.sum_range_id]

/-- A matrix built from a diagonal and two strictly triangular halves. -/
def tri {N : ℕ} {α : Type*} (d : Fin N → α) (u dn : Upper N → α) :
    Matrix (Fin N) (Fin N) α :=
  fun i j =>
    if h : i < j then u ⟨(i, j), h⟩
    else if h : j < i then dn ⟨(j, i), h⟩
    else d i

lemma tri_apply_diag {N : ℕ} {α : Type*} (d : Fin N → α) (u dn : Upper N → α)
    (i : Fin N) :
    tri d u dn i i = d i := by
  unfold tri
  rw [dite_eq_right (lt_irrefl i), dite_eq_right (lt_irrefl i)]

lemma tri_apply_upper {N : ℕ} {α : Type*} (d : Fin N → α) (u dn : Upper N → α)
    (p : Upper N) :
    tri d u dn p.1.1 p.1.2 = u p := by
  unfold tri
  rw [dite_eq_left p.2]

lemma tri_apply_lower {N : ℕ} {α : Type*} (d : Fin N → α) (u dn : Upper N → α)
    (p : Upper N) :
    tri d u dn p.1.2 p.1.1 = dn p := by
  unfold tri
  rw [dite_eq_right (not_lt_of_gt p.2), dite_eq_left p.2]

lemma tri_add {N : ℕ} {α : Type*} [Add α] (d₁ d₂ : Fin N → α)
    (u₁ u₂ dn₁ dn₂ : Upper N → α) :
    tri (d₁ + d₂) (u₁ + u₂) (dn₁ + dn₂) = tri d₁ u₁ dn₁ + tri d₂ u₂ dn₂ := by
  ext i j
  rw [Matrix.add_apply]
  unfold tri
  split_ifs <;> simp [Pi.add_apply]

lemma tri_smul {N : ℕ} {α : Type*} [SMul ℝ α] (r : ℝ) (d : Fin N → α)
    (u dn : Upper N → α) :
    tri (r • d) (r • u) (r • dn) = r • tri d u dn := by
  ext i j
  rw [Matrix.smul_apply]
  unfold tri
  split_ifs <;> simp [Pi.smul_apply]

lemma tri_real_isHermitian {N : ℕ} (d : Fin N → ℝ) (u : Upper N → ℝ) :
    (tri d u u).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  rw [star_trivial]
  obtain hij | rfl | hji := lt_trichotomy i j
  · rw [tri_apply_upper (p := ⟨(i, j), hij⟩), tri_apply_lower (p := ⟨(i, j), hij⟩)]
  · simp [tri_apply_diag]
  · rw [tri_apply_lower (p := ⟨(j, i), hji⟩), tri_apply_upper (p := ⟨(j, i), hji⟩)]

/-- Diagonal entries and the strict upper triangle determine a real symmetric matrix. -/
def realChart {N : ℕ} : (Fin N → ℝ) × (Upper N → ℝ) →ₗ[ℝ]
    selfAdjoint (Matrix (Fin N) (Fin N) ℝ) where
  toFun p := ⟨tri p.1 p.2 p.2, tri_real_isHermitian p.1 p.2⟩
  map_add' p q := by
    apply Subtype.ext
    rw [AddSubgroup.coe_add]
    exact tri_add p.1 q.1 p.2 q.2 p.2 q.2
  map_smul' r p := by
    apply Subtype.ext
    rw [selfAdjoint.val_smul]
    exact tri_smul r p.1 p.2 p.2

/-- Read the diagonal and the strict upper triangle. -/
def realCoords {N : ℕ} (A : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)) :
    (Fin N → ℝ) × (Upper N → ℝ) :=
  (fun i => (A : Matrix (Fin N) (Fin N) ℝ) i i,
    fun p => (A : Matrix (Fin N) (Fin N) ℝ) p.1.1 p.1.2)

lemma real_matrix_eq_tri {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian) :
    A = tri (fun i => A i i) (fun p => A p.1.1 p.1.2) (fun p => A p.1.1 p.1.2) := by
  ext i j
  unfold tri
  by_cases hij : i < j
  · rw [dite_eq_left hij]
  · by_cases hji : j < i
    · rw [dite_eq_right hij, dite_eq_left hji]
      simpa using Matrix.IsHermitian.apply hA j i
    · have heq : i = j := le_antisymm (not_lt.mp hji) (not_lt.mp hij)
      subst heq
      rw [dite_eq_right (lt_irrefl i), dite_eq_right (lt_irrefl i)]

lemma realChart_left {N : ℕ} (p : (Fin N → ℝ) × (Upper N → ℝ)) :
    realCoords (realChart p) = p := by
  refine Prod.ext (funext fun i => ?_) (funext fun q => ?_)
  · change (realChart p : Matrix (Fin N) (Fin N) ℝ) i i = p.1 i
    rw [show (realChart p : Matrix (Fin N) (Fin N) ℝ) = tri p.1 p.2 p.2 from rfl]
    exact tri_apply_diag _ _ _ _
  · change (realChart p : Matrix (Fin N) (Fin N) ℝ) q.1.1 q.1.2 = p.2 q
    rw [show (realChart p : Matrix (Fin N) (Fin N) ℝ) = tri p.1 p.2 p.2 from rfl]
    exact tri_apply_upper _ _ _ _

lemma realChart_right {N : ℕ} (A : selfAdjoint (Matrix (Fin N) (Fin N) ℝ)) :
    realChart (realCoords A) = A := by
  apply Subtype.ext
  rw [show (realChart (realCoords A) : Matrix (Fin N) (Fin N) ℝ) =
      tri (realCoords A).1 (realCoords A).2 (realCoords A).2 from rfl]
  exact (real_matrix_eq_tri (A : Matrix (Fin N) (Fin N) ℝ) A.property).symm

lemma realChart_bijective {N : ℕ} : Function.Bijective (realChart (N := N)) :=
  ⟨fun p q h => by simpa [realChart_left] using congrArg realCoords h,
    fun A => ⟨realCoords A, realChart_right A⟩⟩

/-- Symmetric matrices are the diagonal plus one strict triangle. -/
noncomputable def realHermitianEquiv {N : ℕ} :
    ((Fin N → ℝ) × (Upper N → ℝ)) ≃ₗ[ℝ]
      selfAdjoint (Matrix (Fin N) (Fin N) ℝ) :=
  LinearEquiv.ofBijective (realChart (N := N)) realChart_bijective

/-- `N` diagonal entries and `N (N - 1) / 2` upper entries are `N (N + 1) / 2` numbers. -/
lemma real_count_split (N : ℕ) : N + N * (N - 1) / 2 = N * (N + 1) / 2 := by
  cases N with
  | zero => rfl
  | succ n =>
    rw [Nat.add_comm, Nat.mul_comm (n + 1) (n + 2)]
    exact (Nat.triangle_succ (n + 1)).symm

/-- A real symmetric `N` by `N` matrix is `Kreal N` real numbers. -/
theorem real_hermitian_count (N : ℕ) :
    Module.finrank ℝ (selfAdjoint (Matrix (Fin N) (Fin N) ℝ)) = Kreal N := by
  rw [← LinearEquiv.finrank_eq (realHermitianEquiv (N := N)), Module.finrank_prod,
    Module.finrank_fin_fun ℝ, Module.finrank_fintype_fun_eq_card ℝ, card_upper]
  simpa [Kreal] using real_count_split N

open scoped Quaternion

/-- `star (r • q) = star r • star q` for real `r`. Mathlib has the star, not this instance. -/
local instance : StarModule ℝ ℍ[ℝ] where
  star_smul r q := by rw [Quaternion.star_smul r q, star_trivial r]

lemma tri_quaternion_isHermitian {N : ℕ} (d : Fin N → ℝ) (u : Upper N → ℍ[ℝ]) :
    (tri (fun i => (d i : ℍ[ℝ])) u (fun p => star (u p))).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  obtain hij | rfl | hji := lt_trichotomy i j
  · rw [tri_apply_upper (p := ⟨(i, j), hij⟩), tri_apply_lower (p := ⟨(i, j), hij⟩)]
    simp
  · simp [tri_apply_diag, Quaternion.star_coe]
  · rw [tri_apply_lower (p := ⟨(j, i), hji⟩), tri_apply_upper (p := ⟨(j, i), hji⟩)]

lemma qtri_add {N : ℕ} (d₁ d₂ : Fin N → ℝ) (u₁ u₂ : Upper N → ℍ[ℝ]) :
    tri (fun i => ((d₁ + d₂) i : ℍ[ℝ])) (u₁ + u₂) (fun p => star ((u₁ + u₂) p)) =
      tri (fun i => (d₁ i : ℍ[ℝ])) u₁ (fun p => star (u₁ p)) +
        tri (fun i => (d₂ i : ℍ[ℝ])) u₂ (fun p => star (u₂ p)) := by
  funext i j
  rw [Matrix.add_apply]
  unfold tri
  split_ifs <;> simp [Pi.add_apply, star_add, Quaternion.coe_add]

lemma qtri_smul {N : ℕ} (r : ℝ) (d : Fin N → ℝ) (u : Upper N → ℍ[ℝ]) :
    tri (fun i => ((r • d) i : ℍ[ℝ])) (r • u) (fun p => star ((r • u) p)) =
      r • tri (fun i => (d i : ℍ[ℝ])) u (fun p => star (u p)) := by
  funext i j
  rw [Matrix.smul_apply]
  unfold tri
  by_cases hij : i < j
  · simp [dite_eq_left hij, Pi.smul_apply]
  · by_cases hji : j < i
    · simp [dite_eq_right hij, dite_eq_left hji, Pi.smul_apply]
    · simp [dite_eq_right hij, dite_eq_right hji, Quaternion.coe_mul_eq_smul]

/-- A quaternionic Hermitian matrix: real diagonal, free upper triangle, conjugate below. -/
def quaternionChart {N : ℕ} : (Fin N → ℝ) × (Upper N → ℍ[ℝ]) →ₗ[ℝ]
    selfAdjoint (Matrix (Fin N) (Fin N) ℍ[ℝ]) where
  toFun p := ⟨tri (fun i => (p.1 i : ℍ[ℝ])) p.2 (fun q => star (p.2 q)),
    tri_quaternion_isHermitian p.1 p.2⟩
  map_add' p q := by
    apply Subtype.ext
    rw [AddSubgroup.coe_add]
    exact qtri_add p.1 q.1 p.2 q.2
  map_smul' r p := by
    apply Subtype.ext
    rw [selfAdjoint.val_smul]
    exact qtri_smul r p.1 p.2

/-- Read the real diagonal and the strict upper triangle. -/
def quaternionCoords {N : ℕ} (A : selfAdjoint (Matrix (Fin N) (Fin N) ℍ[ℝ])) :
    (Fin N → ℝ) × (Upper N → ℍ[ℝ]) :=
  (fun i => ((A : Matrix (Fin N) (Fin N) ℍ[ℝ]) i i).re,
    fun p => (A : Matrix (Fin N) (Fin N) ℍ[ℝ]) p.1.1 p.1.2)

lemma quaternion_matrix_eq_tri {N : ℕ} (A : Matrix (Fin N) (Fin N) ℍ[ℝ])
    (hA : A.IsHermitian) :
    A = tri (fun i => ((A i i).re : ℍ[ℝ])) (fun p => A p.1.1 p.1.2)
      (fun p => star (A p.1.1 p.1.2)) := by
  funext i j
  obtain hij | rfl | hji := lt_trichotomy i j
  · rw [tri_apply_upper (p := ⟨(i, j), hij⟩)]
  · rw [tri_apply_diag]
    exact Quaternion.star_eq_self.mp (Matrix.IsHermitian.apply hA i i)
  · rw [tri_apply_lower (p := ⟨(j, i), hji⟩)]
    exact (Matrix.IsHermitian.apply hA i j).symm

lemma quaternionChart_left {N : ℕ} (p : (Fin N → ℝ) × (Upper N → ℍ[ℝ])) :
    quaternionCoords (quaternionChart p) = p := by
  refine Prod.ext (funext fun i => ?_) (funext fun q => ?_)
  · change ((quaternionChart p : Matrix (Fin N) (Fin N) ℍ[ℝ]) i i).re = p.1 i
    rw [show (quaternionChart p : Matrix (Fin N) (Fin N) ℍ[ℝ]) =
        tri (fun k => (p.1 k : ℍ[ℝ])) p.2 (fun t => star (p.2 t)) from rfl,
      tri_apply_diag]
    simp
  · change (quaternionChart p : Matrix (Fin N) (Fin N) ℍ[ℝ]) q.1.1 q.1.2 = p.2 q
    rw [show (quaternionChart p : Matrix (Fin N) (Fin N) ℍ[ℝ]) =
        tri (fun k => (p.1 k : ℍ[ℝ])) p.2 (fun t => star (p.2 t)) from rfl]
    exact tri_apply_upper _ _ _ _

lemma quaternionChart_right {N : ℕ} (A : selfAdjoint (Matrix (Fin N) (Fin N) ℍ[ℝ])) :
    quaternionChart (quaternionCoords A) = A := by
  apply Subtype.ext
  rw [show (quaternionChart (quaternionCoords A) : Matrix (Fin N) (Fin N) ℍ[ℝ]) =
      tri (fun i => ((quaternionCoords A).1 i : ℍ[ℝ])) (quaternionCoords A).2
        (fun p => star ((quaternionCoords A).2 p)) from rfl]
  exact (quaternion_matrix_eq_tri (A : Matrix (Fin N) (Fin N) ℍ[ℝ]) A.property).symm

lemma quaternionChart_bijective {N : ℕ} :
    Function.Bijective (quaternionChart (N := N)) :=
  ⟨fun p q h => by simpa [quaternionChart_left] using congrArg quaternionCoords h,
    fun A => ⟨quaternionCoords A, quaternionChart_right A⟩⟩

/-- Quaternionic Hermitian matrices are a real diagonal plus one strict triangle. -/
noncomputable def quaternionHermitianEquiv {N : ℕ} :
    ((Fin N → ℝ) × (Upper N → ℍ[ℝ])) ≃ₗ[ℝ]
      selfAdjoint (Matrix (Fin N) (Fin N) ℍ[ℝ]) :=
  LinearEquiv.ofBijective (quaternionChart (N := N)) quaternionChart_bijective

lemma finrank_upper_quaternion (N : ℕ) :
    Module.finrank ℝ (Upper N → ℍ[ℝ]) = Fintype.card (Upper N) * 4 := by
  rw [← (Finsupp.linearEquivFunOnFinite ℝ (ℍ[ℝ]) (Upper N)).finrank_eq,
    Module.finrank_finsupp, Quaternion.finrank_eq_four]

/-- Each upper quaternion contributes four reals, and the diagonal contributes one. -/
lemma quaternion_count_split (N : ℕ) :
    N + N * (N - 1) / 2 * 4 = N * (2 * N - 1) := by
  cases N with
  | zero => rfl
  | succ n =>
    rw [Nat.add_sub_cancel n 1, Nat.mul_comm ((n + 1) * n / 2) 4]
    have hd : 2 ∣ (n + 1) * n := Nat.two_dvd_mul_sub_one (n + 1)
    have h4 : 4 * ((n + 1) * n / 2) = 2 * (n + 1) * n := by
      rw [show 4 = 2 * 2 from rfl, Nat.mul_assoc, Nat.mul_div_cancel' hd, ← Nat.mul_assoc]
    have hord : 2 * (n + 1) * n = (n + 1) * (2 * n) := by
      rw [Nat.mul_comm 2 (n + 1), Nat.mul_assoc]
    have hr : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
    calc
      (n + 1) + 4 * ((n + 1) * n / 2)
          = (n + 1) + 2 * (n + 1) * n := by rw [h4]
      _ = (n + 1) + (n + 1) * (2 * n) := by rw [hord]
      _ = (n + 1) * (1 + 2 * n) := by
            nth_rw 1 [← Nat.mul_one (n + 1)]
            rw [← Nat.mul_add]
      _ = (n + 1) * (2 * n + 1) := by rw [Nat.add_comm 1 (2 * n)]
      _ = (n + 1) * (2 * (n + 1) - 1) := by rw [hr.symm]

/-- A quaternionic Hermitian `N` by `N` matrix is `Kquaternion N` real numbers. -/
theorem quaternion_hermitian_count (N : ℕ) :
    Module.finrank ℝ (selfAdjoint (Matrix (Fin N) (Fin N) ℍ[ℝ])) = Kquaternion N := by
  rw [← LinearEquiv.finrank_eq (quaternionHermitianEquiv (N := N)),
    Module.finrank_prod,
    Module.finrank_fin_fun ℝ, finrank_upper_quaternion N, card_upper]
  simpa [Kquaternion] using quaternion_count_split N

/-- Complex, real, and quaternionic Hermitian matrices, as real dimensions. -/
theorem hermitian_counts (N : ℕ) :
    Module.finrank ℝ (selfAdjoint (Matrix (Fin N) (Fin N) ℂ)) = Kcomplex N ∧
      Module.finrank ℝ (selfAdjoint (Matrix (Fin N) (Fin N) ℝ)) = Kreal N ∧
      Module.finrank ℝ (selfAdjoint (Matrix (Fin N) (Fin N) ℍ[ℝ])) =
        Kquaternion N := by
  refine ⟨?_, real_hermitian_count N, quaternion_hermitian_count N⟩
  simpa [Kcomplex] using Composite.hermitian_count N

end HermitianCounts

/-! ## Two small facts used in the text -/

set_option linter.unusedVariables false in
/-- **Why only 00 and 11 are unentangled.** Alice's bit reads 0 with chance `a0` and 1 with
chance `a1`. Bob's reads 0 with chance `b0` and 1 with chance `b1`. The two are prepared
separately, so joint chances are products. If the pair never reads 01 and never reads 10,
then both are certainly 0 or both are certainly 1. -/
theorem product_states_reading_only_00_11 (a0 a1 b0 b1 : ℝ)
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1)
    (ha : a0 + a1 = 1) (hb : b0 + b1 = 1) (h01 : a0 * b1 = 0) (h10 : a1 * b0 = 0) :
    (a0 = 1 ∧ b0 = 1) ∨ (a1 = 1 ∧ b1 = 1) := by
  rcases mul_eq_zero.mp h01 with h | h
  · right
    have ha1' : a1 = 1 := by linarith
    rw [ha1', one_mul] at h10
    exact ⟨ha1', by linarith⟩
  · left
    have hb0' : b0 = 1 := by linarith
    rw [hb0', mul_one] at h10
    exact ⟨by linarith, hb0'⟩

/-- **Counting a pair.** If Alice's state space has `dA` dimensions and Bob's has `dB`, the
pair has `(dA + 1) (dB + 1) - 1 = dA + dB + dA * dB` dimensions: Alice's numbers, Bob's
numbers, and one for each pairing of the two. -/
theorem composite_count (dA dB : ℕ) : (dA + 1) * (dB + 1) - 1 = dA + dB + dA * dB := by
  have h : (dA + 1) * (dB + 1) = dA + dB + dA * dB + 1 := by ring
  rw [h, Nat.add_sub_cancel]

/-- Two qubits: `15 = 3 + 3 + 9`. -/
theorem two_qubit_count : (3 + 1) * (3 + 1) - 1 = 15 ∧ 15 = 3 + 3 + 3 * 3 := by decide

end Theory.Counting
