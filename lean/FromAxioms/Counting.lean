import Mathlib

/-!
# Step 3: counting fixes the dimension

`K N` is the count of numbers needed to fix the state of a system with `N` levels.
The count includes one extra number for the overall normalization.

* A2 (local tomography) says the count multiplies when two systems are joined:
  `K (a * b) = K a * K b`.
* A3 (subspaces) says a system with more levels needs more numbers: `K` is strictly increasing.

The main theorem `counting_power_law` shows that then `K N = N ^ r` for a whole number `r ≥ 1`.
So the ball of a bit has `d = 2 ^ r - 1` dimensions: 1, 3, 7, 15, and so on.

The file also checks the four theories of the page's figure (classical, complex, real and
quaternionic) against the two conditions, and it proves two small facts used in the text.

Nothing here says which exponent nature picks. That `r = 2` is the one that survives is a
cited theorem on the page and is not proved in this file.
-/

namespace FromAxioms.Counting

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
a system with `N` levels. Suppose the count multiplies when systems are joined (A2) and grows
with the number of levels (A3). Then `K N = N ^ r` for one whole number `r ≥ 1`. -/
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

/-- A2 as a statement about counts: joining two systems multiplies the count. -/
def CountMultiplies (K : ℕ → ℕ) : Prop := ∀ a b, 1 ≤ a → 1 ≤ b → K (a * b) = K a * K b

/-- A3 as a statement about counts: more levels need more numbers. -/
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

/-- **Real quantum theory fails A2.** Two real bits need 10 numbers, and 3 times 3 is 9. -/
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

/-- **Quaternionic quantum theory fails A2.** Two quaternionic bits need 28 numbers, and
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

end FromAxioms.Counting
