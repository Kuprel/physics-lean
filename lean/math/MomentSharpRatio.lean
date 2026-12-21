import math.MomentSharpTwo
import math.MomentPrefix

/-!
# The ratio tolerance `3/5` is optimal

**What `two` and `three_fifths` give** (`ratio_readings`). Take a finite table admitted by
`MomentApproximation.two`: strictly increasing real orders `sᵢ`, positive values `Mᵢ` and
`OrderedSlopes s (log M)`. Read it through any family of ratios `g_q · M(num r)/M(den r)`, where
the positive gain `g_q` is shared by all readings `r` of a group `q`. Then one nonnegative
combination of finitely many powers `L(t) = ∑ₖ aₖ xₖ^t` reproduces every reading with the gains
`4/5 · g_q`, within relative error strictly below `3/5`: `two` gives `M < L < 2M` at every order
and `three_fifths` turns this into the ratio bounds.

**Optimality.** Sketch 2 of `ads_cft_handoff.md` uses four readings at five orders
`s₀ < … < s₄` (in the symmetric case `m-b, m-a, m, m+a, m+b`): `g M₁/M₀` and `g M₄/M₃` share the
gain `g`, and `h M₂/M₁` and `h M₃/M₂` share the gain `h` (`Reproduces`). Call `δ` universal
(`Universal δ`) if for every five-entry table admitted by `two` and all positive gains `g, h`, some
nonnegative combination of finitely many powers, with real gains `g', h'` of its own, reproduces
the four readings within relative error `δ`. Then (`universal_iff`)

  `Universal δ ↔ 3/5 ≤ δ`.

The fitted gains are free here, so the lower bound is stronger than one for the fixed gains
`4/5 · g` of `three_fifths`. In the format of `ratio_readings`, `ratio_readings_sharp` says that for
`δ < 3/5` one table and the four readings above (all gains `1`) defeat every finite combination of
powers and every choice of gains shared within the two groups.

For `δ < 3/5` the counterexample (`ratio_counterexample`) is the table `exp (c |t| + t²)` at the
symmetric orders `-1, -γ, 0, γ, 1`, with gains `g = h = 1`; it is even strictly log-convex.
Removing the gains (`eliminate`) forces `√s A ≤ A'` and `√s A B' ≤ A' B` for the spreads
`A, B` of the table and `A', B'` of the moments, `s = (1-δ)/(1+δ)`. Then `ratio_bound` gives
`√s A ≤ cosh (γ arcosh B)`, and `parameters` contradicts it because `1/√s < 2`. The proof does
not use the assumption `b > 2a` of sketch 2.

Not covered: reading schemes other than these four readings, tables that are not admitted by
`two`, and fits by measures with infinitely many atoms.
-/
namespace Theory.MomentSharp
noncomputable section
set_option autoImplicit false

open Real Finset
open MomentApproximation (OrderedSlopes two three_fifths)

/-- `R'` reproduces `R` within relative error `δ`. -/
def Near (δ R R' : ℝ) : Prop := (1 - δ) * R ≤ R' ∧ R' ≤ (1 + δ) * R

/-- The four readings of sketch 2 at five orders: `g M₁/M₀`, `g M₄/M₃` (gain `g`) and
`h M₂/M₁`, `h M₃/M₂` (gain `h`). `Reproduces δ M L g h g' h'` says that the readings of `L` with
gains `g', h'` reproduce those of `M` with gains `g, h` within relative error `δ`. -/
def Reproduces (δ : ℝ) (M L : Fin 5 → ℝ) (g h g' h' : ℝ) : Prop :=
  Near δ (g * (M 1 / M 0)) (g' * (L 1 / L 0)) ∧ Near δ (g * (M 4 / M 3)) (g' * (L 4 / L 3)) ∧
    Near δ (h * (M 2 / M 1)) (h' * (L 2 / L 1)) ∧ Near δ (h * (M 3 / M 2)) (h' * (L 3 / L 2))

/-- `δ` is a universal tolerance for the four readings: for every table admitted by
`MomentApproximation.two` and all positive gains `g, h`, some nonnegative combination of finitely
many powers reproduces the readings within relative error `δ`, with gains of its own. -/
def Universal (δ : ℝ) : Prop :=
  ∀ (s M : Fin 5 → ℝ) (g h : ℝ), StrictMono s → (∀ i, 0 < M i) →
    OrderedSlopes s (fun i => log (M i)) → 0 < g → 0 < h →
    ∃ (n : ℕ) (a x : Fin n → ℝ) (g' h' : ℝ), (∀ k, 0 ≤ a k) ∧ (∀ k, 0 < x k) ∧
      Reproduces δ M (fun j => ∑ k, a k * x k ^ s j) g h g' h'

/-- **What `two` and `three_fifths` give for ratio readings.** For a table admitted by
`MomentApproximation.two` and ratio readings `g (grp r) · M (num r) / M (den r)` with positive
gains shared within groups, one nonnegative combination of finitely many powers reproduces every
reading with the gains `4/5 · g`, within relative error strictly below `3/5`. -/
theorem ratio_readings {ι : Type*} [LinearOrder ι] [Fintype ι] [Nonempty ι] {ρ Γ : Type*}
    {s M : ι → ℝ} (p : StrictMono s) (u : ∀ i, 0 < M i)
    (h : OrderedSlopes s (fun i => log (M i))) (num den : ρ → ι) (grp : ρ → Γ) (g : Γ → ℝ)
    (hg : ∀ q, 0 < g q) :
    ∃ a x : ι → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 < x i) ∧ ∀ r,
      (1 - 3 / 5) * (g (grp r) * (M (num r) / M (den r))) <
          4 / 5 * g (grp r) * ((∑ i, a i * x i ^ s (num r)) / ∑ i, a i * x i ^ s (den r)) ∧
        4 / 5 * g (grp r) * ((∑ i, a i * x i ^ s (num r)) / ∑ i, a i * x i ^ s (den r)) <
          (1 + 3 / 5) * (g (grp r) * (M (num r) / M (den r))) := by
  obtain ⟨a, x, ha, hx, hfit⟩ := two p u h
  exact ⟨a, x, ha, hx, fun r => three_fifths (u (num r)) (u (den r)) (hg (grp r))
    (hfit (num r)).1 (hfit (num r)).2 (hfit (den r)).1 (hfit (den r)).2⟩

/-- Every tolerance `δ ≥ 3/5` is universal. -/
theorem universal_of {δ : ℝ} (hδ : 3 / 5 ≤ δ) : Universal δ := by
  intro s M g h p u hM hg hh
  obtain ⟨a, x, ha, hx, hfit⟩ := two p u hM
  have near : ∀ {G : ℝ} (i j : Fin 5), 0 < G →
      Near δ (G * (M i / M j)) (4 / 5 * G * ((∑ k, a k * x k ^ s i) / ∑ k, a k * x k ^ s j)) := by
    intro G i j hG
    obtain ⟨l, r⟩ := three_fifths (u i) (u j) hG (hfit i).1 (hfit i).2 (hfit j).1 (hfit j).2
    have hR : 0 < G * (M i / M j) := mul_pos hG (div_pos (u i) (u j))
    generalize G * (M i / M j) = R at l r hR ⊢
    generalize 4 / 5 * G * ((∑ k, a k * x k ^ s i) / ∑ k, a k * x k ^ s j) = F at l r ⊢
    unfold Near
    constructor <;> nlinarith
  refine ⟨5, a, x, 4 / 5 * g, 4 / 5 * h, ha, hx, ?_⟩
  unfold Reproduces
  exact ⟨near 1 0 hg, near 4 3 hg, near 2 1 hh, near 3 2 hh⟩

/-- A reproduction of a positive table forces `δ ≥ 0`. -/
theorem reproduces_nonneg {δ : ℝ} {M L : Fin 5 → ℝ} {g h g' h' : ℝ} (hM : ∀ i, 0 < M i)
    (hg : 0 < g) (r : Reproduces δ M L g h g' h') : 0 ≤ δ := by
  obtain ⟨⟨l1, u1⟩, -⟩ := r
  have hR : 0 < g * (M 1 / M 0) := mul_pos hg (div_pos (hM 1) (hM 0))
  nlinarith

/-- A reproduction within `δ < 1` makes the fitted reading `L 2 / L 1` nonzero. -/
theorem fitted_ne {δ : ℝ} {M L : Fin 5 → ℝ} {g h g' h' : ℝ} (hδ : δ < 1) (hM : ∀ i, 0 < M i)
    (hh : 0 < h) (r : Reproduces δ M L g h g' h') : L 2 / L 1 ≠ 0 := by
  obtain ⟨-, -, ⟨l3, -⟩, -⟩ := r
  intro e
  rw [e, mul_zero] at l3
  have : 0 < (1 - δ) * (h * (M 2 / M 1)) :=
    mul_pos (by linarith) (mul_pos hh (div_pos (hM 2) (hM 1)))
  linarith

/-- **Removing the gains.** A reproduction of the four readings of `M` by positive `L` gives
`(1-δ) M₁M₃ L₂² ≤ (1+δ) M₂² L₁L₃` and `(1-δ) M₁M₃ L₀L₄ ≤ (1+δ) M₀M₄ L₁L₃`. -/
theorem eliminate {δ : ℝ} {M L : Fin 5 → ℝ} {g h g' h' : ℝ} (hM : ∀ i, 0 < M i)
    (hL : ∀ i, 0 < L i) (hg : 0 < g) (hh : 0 < h) (r : Reproduces δ M L g h g' h') :
    (1 - δ) * (M 1 * M 3) * L 2 ^ 2 ≤ (1 + δ) * M 2 ^ 2 * (L 1 * L 3) ∧
      (1 - δ) * (M 1 * M 3) * (L 0 * L 4) ≤ (1 + δ) * (M 0 * M 4) * (L 1 * L 3) := by
  obtain ⟨⟨l1, -⟩, ⟨-, u2⟩, ⟨-, u3⟩, ⟨l4, -⟩⟩ := r
  have c1 := gain_cross (div_pos (hL 3) (hL 2)).le (div_pos (hL 2) (hL 1)).le l4 u3
  have c2 := gain_cross (div_pos (hL 1) (hL 0)).le (div_pos (hL 4) (hL 3)).le l1 u2
  constructor
  · have k := mul_le_mul_of_nonneg_right c1
      (div_pos (mul_pos (mul_pos (mul_pos (hM 1) (hM 2)) (hL 1)) (hL 2)) hh).le
    have e1 : (1 - δ) * (h * (M 3 / M 2)) * (L 2 / L 1) * (M 1 * M 2 * L 1 * L 2 / h) =
        (1 - δ) * (M 1 * M 3) * L 2 ^ 2 * (h / h) * (M 2 / M 2) * (L 1 / L 1) := by ring
    have e2 : (1 + δ) * (h * (M 2 / M 1)) * (L 3 / L 2) * (M 1 * M 2 * L 1 * L 2 / h) =
        (1 + δ) * M 2 ^ 2 * (L 1 * L 3) * (h / h) * (M 1 / M 1) * (L 2 / L 2) := by ring
    rw [e1, e2, div_self hh.ne', div_self (hM 2).ne', div_self (hL 1).ne',
      div_self (hM 1).ne', div_self (hL 2).ne'] at k
    simpa only [mul_one] using k
  · have k := mul_le_mul_of_nonneg_right c2
      (div_pos (mul_pos (mul_pos (mul_pos (hM 0) (hM 3)) (hL 0)) (hL 3)) hg).le
    have e1 : (1 - δ) * (g * (M 1 / M 0)) * (L 4 / L 3) * (M 0 * M 3 * L 0 * L 3 / g) =
        (1 - δ) * (M 1 * M 3) * (L 0 * L 4) * (g / g) * (M 0 / M 0) * (L 3 / L 3) := by ring
    have e2 : (1 + δ) * (g * (M 4 / M 3)) * (L 1 / L 0) * (M 0 * M 3 * L 0 * L 3 / g) =
        (1 + δ) * (M 0 * M 4) * (L 1 * L 3) * (g / g) * (M 3 / M 3) * (L 0 / L 0) := by ring
    rw [e1, e2, div_self hg.ne', div_self (hM 0).ne', div_self (hL 3).ne',
      div_self (hM 3).ne', div_self (hL 0).ne'] at k
    simpa only [mul_one] using k

/-- **The counterexample below `3/5`.** For `δ < 3/5` there is a five-entry table with strictly
increasing (symmetric) orders and positive, strictly log-convex values whose four readings with
gains `g = h = 1` no nonnegative combination of finitely many powers reproduces within relative
error `δ`, whatever its gains. -/
theorem ratio_counterexample {δ : ℝ} (hδ : δ < 3 / 5) :
    ∃ s M : Fin 5 → ℝ, StrictMono s ∧ (∀ i, 0 < M i) ∧
      OrderedSlopes s (fun i => log (M i)) ∧ StrictSlopes s (fun i => log (M i)) ∧
      ∀ (n : ℕ) (a x : Fin n → ℝ) (g' h' : ℝ), (∀ k, 0 ≤ a k) → (∀ k, 0 < x k) →
        ¬ Reproduces δ M (fun j => ∑ k, a k * x k ^ s j) 1 1 g' h' := by
  rcases lt_or_ge δ 0 with hneg | δ0
  · refine ⟨orders (1 / 2), table (1 / 2) 0 1, orders_strictMono (by norm_num) (by norm_num),
      fun _ => exp_pos _, table_ordered (by norm_num) (by norm_num) le_rfl zero_le_one,
      table_strict (by norm_num) (by norm_num) le_rfl one_pos, ?_⟩
    intro n a x g' h' _ _ r
    have hM : ∀ i, 0 < table (1 / 2) 0 1 i := fun _ => exp_pos _
    exact absurd (reproduces_nonneg hM one_pos r) (not_le.mpr hneg)
  have h1δ : 0 < 1 + δ := by linarith
  have hdδ : 0 < 1 - δ := by linarith
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = √((1 - δ) / (1 + δ)) := ⟨_, rfl⟩
  have hσ2 : σ ^ 2 = (1 - δ) / (1 + δ) := by rw [hσ, sq_sqrt (div_pos hdδ h1δ).le]
  have hσh : 1 / 2 < σ := by
    rw [hσ]
    apply lt_sqrt_of_sq_lt
    rw [lt_div_iff₀ h1δ]
    nlinarith
  have hF : 1 / σ < 2 := by
    rw [div_lt_iff₀ (show (0:ℝ) < σ by linarith)]
    linarith
  obtain ⟨γ, c, g0, g1, hc, key⟩ := parameters (ε := 1) hF le_rfl
  refine ⟨orders γ, table γ c 1, orders_strictMono g0 g1, fun _ => exp_pos _,
    table_ordered g0 g1 hc zero_le_one, table_strict g0 g1 hc one_pos, ?_⟩
  intro n a x g' h' ha hx r
  have r' : Reproduces δ (table γ c 1) (fun j => power a x (orders γ j)) 1 1 g' h' := r
  have hM : ∀ i, 0 < table γ c 1 i := fun _ => exp_pos _
  have hne : power a x (orders γ 2) / power a x (orders γ 1) ≠ 0 :=
    fitted_ne (by linarith) hM one_pos r'
  rw [orders_two] at hne
  have h0 : 0 < power a x 0 :=
    lt_of_le_of_ne (power_nonneg ha hx 0) (Ne.symm (div_ne_zero_iff.mp hne).1)
  have hL : ∀ j, 0 < power a x (orders γ j) := fun j => power_pos ha hx h0 _
  obtain ⟨E1, E2⟩ := eliminate hM hL one_pos one_pos r'
  simp only [orders_zero, orders_one, orders_two, orders_three, orders_four, table_zero,
    table_one g0, table_two, table_three g0, table_four] at E1 E2
  obtain ⟨α, hα⟩ : ∃ α, α = exp (c * γ + 1 * γ ^ 2) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = exp (c + 1) := ⟨_, rfl⟩
  rw [← hα] at E1 E2
  rw [← hβ] at E2 key
  have hβ1 : 1 ≤ β := by
    rw [hβ]
    exact one_le_exp (by linarith)
  have hP : ∀ t, 0 ≤ power a x t := power_nonneg ha hx
  have u : σ * α * power a x 0 ≤ √(power a x (-γ) * power a x γ) := by
    apply le_sqrt_of_sq_le
    have e : (σ * α * power a x 0) ^ 2 = σ ^ 2 * (α * α * power a x 0 ^ 2) := by ring
    rw [e, hσ2, div_mul_eq_mul_div, div_le_iff₀ h1δ]
    linarith [E1]
  have v : σ * α * √(power a x (-1) * power a x 1) ≤ √(power a x (-γ) * power a x γ) * β := by
    rw [← sqrt_sq (zero_le_one.trans hβ1), ← sqrt_mul (mul_nonneg (hP _) (hP _))]
    apply le_sqrt_of_sq_le
    have e : (σ * α * √(power a x (-1) * power a x 1)) ^ 2 =
        σ ^ 2 * (α * α * (power a x (-1) * power a x 1)) := by
      rw [mul_pow, sq_sqrt (mul_nonneg (hP _) (hP _))]
      ring
    rw [e, hσ2, div_mul_eq_mul_div, div_le_iff₀ h1δ]
    linarith [E2]
  have rb := ratio_bound ha hx g0 g1 h0 hβ1 u v
  rw [div_one] at rb
  have up := curve_upper g0.le hβ1
  have hαc : exp (c * γ) ≤ α := by
    rw [hα]
    exact exp_le_exp.mpr (by nlinarith [sq_nonneg γ])
  have hσ0 : 0 < σ := by linarith
  have bound : α ≤ 1 / σ * ((exp (γ * log (2 * β)) + 1) / 2) := by
    rw [one_div_mul_eq_div, le_div_iff₀ hσ0]
    linarith
  linarith

/-- No tolerance below `3/5` is universal. -/
theorem not_universal {δ : ℝ} (hδ : δ < 3 / 5) : ¬ Universal δ := by
  intro U
  obtain ⟨s, M, p, u, h, -, no⟩ := ratio_counterexample hδ
  obtain ⟨n, a, x, g', h', ha, hx, r⟩ := U s M 1 1 p u h one_pos one_pos
  exact no n a x g' h' ha hx r

/-- **The ratio tolerance `3/5` is optimal**: a tolerance is universal for the four readings
exactly when it is at least `3/5`. -/
theorem universal_iff (δ : ℝ) : Universal δ ↔ 3 / 5 ≤ δ :=
  ⟨fun U => not_lt.mp fun h => not_universal h U, universal_of⟩

/-- Numerators of the four readings of sketch 2, as a family indexed by `Fin 4`. -/
def readNum : Fin 4 → Fin 5 := ![1, 4, 2, 3]

/-- Denominators of the four readings of sketch 2. -/
def readDen : Fin 4 → Fin 5 := ![0, 3, 1, 2]

/-- Gain groups of the four readings: the first two share one gain, the last two another. -/
def readGroup : Fin 4 → Fin 2 := ![0, 0, 1, 1]

/-- **`3/5` cannot be lowered in `ratio_readings`.** For `δ < 3/5` there is a five-entry table
admitted by `MomentApproximation.two` (strictly increasing orders, positive values,
`OrderedSlopes`) whose four readings `M (readNum r) / M (readDen r)` (all gains `1`) are not
reproduced within relative error `δ` by any nonnegative combination of finitely many powers with
any real gains `g' q` shared within the two groups `readGroup`. -/
theorem ratio_readings_sharp {δ : ℝ} (hδ : δ < 3 / 5) :
    ∃ s M : Fin 5 → ℝ, StrictMono s ∧ (∀ i, 0 < M i) ∧ OrderedSlopes s (fun i => log (M i)) ∧
      ∀ (n : ℕ) (a x : Fin n → ℝ) (g' : Fin 2 → ℝ), (∀ k, 0 ≤ a k) → (∀ k, 0 < x k) →
        ¬ ∀ r, Near δ (M (readNum r) / M (readDen r)) (g' (readGroup r) *
          ((∑ k, a k * x k ^ s (readNum r)) / ∑ k, a k * x k ^ s (readDen r))) := by
  obtain ⟨s, M, p, u, h, -, no⟩ := ratio_counterexample hδ
  refine ⟨s, M, p, u, h, fun n a x g' ha hx H => no n a x (g' 0) (g' 1) ha hx ?_⟩
  unfold Reproduces
  simp only [one_mul]
  exact ⟨H 0, H 1, H 2, H 3⟩

end
end Theory.MomentSharp
