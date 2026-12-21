import math.MomentSharpSpread
import math.MomentApproximation

/-!
# The factor two in `MomentApproximation.two` is optimal

`MomentApproximation.two` fits every finite table of strictly increasing real orders `sⱼ` and
positive values `Mⱼ` with `OrderedSlopes s (log M)` (discrete log-convexity) by moments of at most
as many atoms as readings, with `Mⱼ < ∑ᵢ aᵢ xᵢ^(sⱼ) < 2 Mⱼ` for all `j`.

`two_optimal` shows the factor `2` cannot be lowered: for every `F < 2` there is a five-entry
table satisfying the same hypotheses, even strictly log-convex (`StrictSlopes`), such that no
nonnegative combination of finitely many powers (any number of atoms `aₖ ≥ 0` at points
`xₖ > 0`) satisfies `Mⱼ ≤ ∑ₖ aₖ xₖ^(sⱼ) ≤ F Mⱼ` for all `j`.

The table has orders `-1, -γ, 0, γ, 1` and values `exp (c |t| + ε t²)` (`table γ c ε`); for
`ε = 0` these are `r^|t|` with `r = e^c`, for `ε > 0` they are strictly log-convex. The proof:

* `fit_forces`: a fit within factor `F` forces `e^{cγ + εγ²} ≤ F · C(e^{c+ε})`, where
  `C(z) = cosh (γ arcosh z)`. This is `fit_bound` of `MomentSharpSpread`, which rests on the
  spread inequality `A ≤ C(B)` for moments and on `C(z)/z` decreasing. For `ε = 0` it reads
  `r^a ≤ F C(r^b)` with `a = γ`, `b = 1`.
* `C(z) ≤ ((2z)^γ + 1)/2`, so a fit gives `e^{cγ} (1 - F 2^γ e^{γε}/2) ≤ F/2`. Since
  `F < 2`, first `γ` small and then `c` large contradict this (`parameters`).

`factor_iff` packages both directions for five-entry tables: a factor `F` always admits a fit
`M < L < F M` exactly when `F ≥ 2`. `limit_bound` records the obstruction at a fixed ratio
`γ`: if every table `r^|t|` (`ε = 0`, all `r = e^c ≥ 1`) at the orders `-1, -γ, 0, γ, 1` admits
a fit within factor `F`, then `F ≥ 2^{1-γ}`. Whether `2^{1-γ}` is attained at fixed `γ` is not
addressed.

This was sketched in `ads_cft_handoff.md` (sketch 1); the Lean proof uses the repository's sharp
envelope `SymmetricMoments.envelope`. Only finitely many atoms are excluded; the statement says
nothing about fits by measures with infinitely many atoms, and nothing about tables of fewer
than five readings.
-/
namespace Theory.MomentSharp
noncomputable section
set_option autoImplicit false

open Real Finset
open MomentApproximation (OrderedSlopes)

universe u

/-- Strict discrete log-convexity: every chord slope is strictly below the next one. -/
def StrictSlopes {ι : Type*} [LinearOrder ι] (s v : ι → ℝ) : Prop :=
  ∀ i j k, i < j → j < k → (v j - v i) / (s j - s i) < (v k - v j) / (s k - s j)

/-- The five orders `-1, -γ, 0, γ, 1`. -/
def orders (γ : ℝ) : Fin 5 → ℝ := ![-1, -γ, 0, γ, 1]

/-- The convex profile `c |t| + ε t²` of the table. -/
def profile (c ε t : ℝ) : ℝ := c * |t| + ε * t ^ 2

/-- The table `exp (c |t| + ε t²)` at the five orders; `r^|t|` with `r = e^c` when `ε = 0`. -/
def table (γ c ε : ℝ) (i : Fin 5) : ℝ := exp (profile c ε (orders γ i))

theorem orders_zero (γ : ℝ) : orders γ 0 = -1 := rfl
theorem orders_one (γ : ℝ) : orders γ 1 = -γ := rfl
theorem orders_two (γ : ℝ) : orders γ 2 = 0 := rfl
theorem orders_three (γ : ℝ) : orders γ 3 = γ := rfl
theorem orders_four (γ : ℝ) : orders γ 4 = 1 := rfl

theorem orders_strictMono {γ : ℝ} (g0 : 0 < γ) (g1 : γ < 1) : StrictMono (orders γ) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
  fin_cases i
  · show (-1 : ℝ) < -γ
    linarith
  · show -γ < (0 : ℝ)
    linarith
  · show (0 : ℝ) < γ
    exact g0
  · show γ < (1 : ℝ)
    exact g1

theorem profile_convex {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 ≤ ε) :
    ConvexOn ℝ Set.univ (profile c ε) := by
  refine ⟨convex_univ, fun t _ r _ a b ha hb hab => ?_⟩
  simp only [profile, smul_eq_mul]
  have h1 := abs_add_le (a * t) (b * r)
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h1
  obtain rfl : b = 1 - a := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hc,
    mul_nonneg (mul_nonneg (mul_nonneg hε ha) hb) (sq_nonneg (t - r))]

theorem profile_strictConvex {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) :
    StrictConvexOn ℝ Set.univ (profile c ε) := by
  refine ⟨convex_univ, fun t _ r _ htr a b ha hb hab => ?_⟩
  simp only [profile, smul_eq_mul]
  have h1 := abs_add_le (a * t) (b * r)
  rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb] at h1
  obtain rfl : b = 1 - a := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hc,
    mul_pos (mul_pos (mul_pos hε ha) hb) (sq_pos_iff.mpr (sub_ne_zero.mpr htr))]

theorem table_log (γ c ε : ℝ) :
    (fun i => log (table γ c ε i)) = fun i => profile c ε (orders γ i) :=
  funext fun _ => log_exp _

/-- The table satisfies the exact hypothesis of `MomentApproximation.two`. -/
theorem table_ordered {γ c ε : ℝ} (g0 : 0 < γ) (g1 : γ < 1) (hc : 0 ≤ c) (hε : 0 ≤ ε) :
    OrderedSlopes (orders γ) (fun i => log (table γ c ε i)) := by
  rw [table_log]
  intro i j k p q
  exact (profile_convex hc hε).slope_mono_adjacent (Set.mem_univ _) (Set.mem_univ _)
    (orders_strictMono g0 g1 p) (orders_strictMono g0 g1 q)

/-- For `ε > 0` the table is strictly log-convex. -/
theorem table_strict {γ c ε : ℝ} (g0 : 0 < γ) (g1 : γ < 1) (hc : 0 ≤ c) (hε : 0 < ε) :
    StrictSlopes (orders γ) (fun i => log (table γ c ε i)) := by
  rw [table_log]
  intro i j k p q
  exact (profile_strictConvex hc hε).slope_strict_mono_adjacent (Set.mem_univ _)
    (Set.mem_univ _) (orders_strictMono g0 g1 p) (orders_strictMono g0 g1 q)

theorem table_zero (γ c ε : ℝ) : table γ c ε 0 = exp (c + ε) := by
  rw [table, orders_zero, profile, abs_neg, abs_one, neg_one_sq, mul_one, mul_one]

theorem table_one {γ : ℝ} (g0 : 0 < γ) (c ε : ℝ) :
    table γ c ε 1 = exp (c * γ + ε * γ ^ 2) := by
  rw [table, orders_one, profile, abs_neg, abs_of_pos g0, neg_sq]

theorem table_two (γ c ε : ℝ) : table γ c ε 2 = 1 := by
  rw [table, orders_two]
  simp [profile]

theorem table_three {γ : ℝ} (g0 : 0 < γ) (c ε : ℝ) :
    table γ c ε 3 = exp (c * γ + ε * γ ^ 2) := by
  rw [table, orders_three, profile, abs_of_pos g0]

theorem table_four (γ c ε : ℝ) : table γ c ε 4 = exp (c + ε) := by
  rw [table, orders_four, profile, abs_one, one_pow, mul_one, mul_one]

/-- **The obstruction for the five-entry table.** A fit within factor `F` by finitely many atoms
forces `1 ≤ F` and `e^{cγ + εγ²} ≤ F · cosh (γ arcosh e^{c+ε})`. -/
theorem fit_forces {γ c ε F : ℝ} (g0 : 0 < γ) (g1 : γ < 1) (hc : 0 ≤ c) (hε : 0 ≤ ε)
    {κ : Type*} [Fintype κ] {a x : κ → ℝ} (ha : ∀ k, 0 ≤ a k) (hx : ∀ k, 0 < x k)
    (h : ∀ j, table γ c ε j ≤ ∑ k, a k * x k ^ orders γ j ∧
      ∑ k, a k * x k ^ orders γ j ≤ F * table γ c ε j) :
    1 ≤ F ∧ exp (c * γ + ε * γ ^ 2) ≤ F * curve γ (exp (c + ε)) := by
  have h' : ∀ j, table γ c ε j ≤ power a x (orders γ j) ∧
      power a x (orders γ j) ≤ F * table γ c ε j := h
  obtain ⟨l0, u0⟩ := h' 0
  obtain ⟨l1, u1⟩ := h' 1
  obtain ⟨l2, u2⟩ := h' 2
  obtain ⟨l3, u3⟩ := h' 3
  obtain ⟨l4, u4⟩ := h' 4
  rw [orders_zero, table_zero] at l0 u0
  rw [orders_one, table_one g0] at l1 u1
  rw [orders_two, table_two] at l2 u2
  rw [orders_three, table_three g0] at l3 u3
  rw [orders_four, table_four] at l4 u4
  have h0 : 0 < power a x 0 := lt_of_lt_of_le one_pos l2
  have F1 : 1 ≤ F := by linarith
  refine ⟨F1, ?_⟩
  have e1 : 1 ≤ exp (c + ε) := one_le_exp (by linarith)
  have β0 : 0 ≤ F * exp (c + ε) := mul_nonneg (by linarith) (exp_pos _).le
  have lo : exp (c * γ + ε * γ ^ 2) ≤ √(power a x (-γ) * power a x γ) := by
    rw [← sqrt_mul_self (exp_pos (c * γ + ε * γ ^ 2)).le]
    exact sqrt_le_sqrt (mul_le_mul l1 l3 (exp_pos _).le (power_nonneg ha hx _))
  have hi : √(power a x (-1) * power a x 1) ≤ F * exp (c + ε) := by
    rw [← sqrt_mul_self β0]
    exact sqrt_le_sqrt (mul_le_mul u0 u4 (power_nonneg ha hx _) β0)
  have b := fit_bound ha hx g0 g1 h0 (show power a x 0 ≤ F by linarith)
    (le_mul_of_one_le_right (by linarith) e1) lo hi
  rwa [div_one, mul_div_cancel_left₀ _ (show F ≠ 0 by linarith)] at b

/-- Explicit parameters: for `F < 2` and `ε ≤ 1` there are `0 < γ < 1` and `c ≥ 0` with
`F ((2 e^{c+ε})^γ + 1)/2 < e^{cγ}`. -/
theorem parameters {F ε : ℝ} (hF : F < 2) (hε1 : ε ≤ 1) :
    ∃ γ c : ℝ, 0 < γ ∧ γ < 1 ∧ 0 ≤ c ∧
      F * ((exp (γ * log (2 * exp (c + ε))) + 1) / 2) < exp (c * γ) := by
  obtain ⟨G, G1, G2, FG⟩ : ∃ G : ℝ, 1 ≤ G ∧ G < 2 ∧ F ≤ G :=
    ⟨max F 1, le_max_right _ _, max_lt hF one_lt_two, le_max_left _ _⟩
  have G0 : 0 < G := by linarith
  have l2 : 0 < log 2 := log_pos one_lt_two
  have q0 : 0 < 2 / G := div_pos two_pos G0
  have ℓ0 : 0 < log (2 / G) := log_pos ((one_lt_div G0).mpr G2)
  have ℓ2 : log (2 / G) ≤ log 2 := log_le_log q0 (div_le_self zero_le_two G1)
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = log (2 / G) / 2 / (log 2 + 1) := ⟨_, rfl⟩
  have K0 : 0 < log 2 + 1 := by linarith
  have γ0 : 0 < γ := by
    rw [hγ]
    exact div_pos (by linarith) K0
  have γ1 : γ < 1 := by
    rw [hγ, div_lt_one K0]
    linarith
  have hγK : γ * (log 2 + 1) = log (2 / G) / 2 := by
    rw [hγ]
    exact div_mul_cancel₀ _ K0.ne'
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = G / 2 * exp (γ * (log 2 + ε)) := ⟨_, rfl⟩
  have θ1 : θ < 1 := by
    have a : exp (γ * (log 2 + ε)) ≤ exp (log (2 / G) / 2) := by
      rw [← hγK]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) γ0.le)
    have b : exp (log (2 / G) / 2) < 2 / G :=
      calc exp (log (2 / G) / 2) < exp (log (2 / G)) := exp_lt_exp.mpr (by linarith)
        _ = 2 / G := exp_log q0
    have c' : G / 2 * (2 / G) = 1 := by
      rw [div_mul_div_comm, mul_comm G 2, div_self (mul_pos two_pos G0).ne']
    rw [hθ]
    calc G / 2 * exp (γ * (log 2 + ε)) ≤ G / 2 * exp (log (2 / G) / 2) :=
          mul_le_mul_of_nonneg_left a (by linarith)
      _ < G / 2 * (2 / G) := mul_lt_mul_of_pos_left b (by linarith)
      _ = 1 := c'
  have θ0 : 0 ≤ θ := by
    rw [hθ]
    exact mul_nonneg (by linarith) (exp_pos _).le
  have h1θ : 0 < 1 - θ := by linarith
  refine ⟨γ, G / 2 / (1 - θ) / γ, γ0, γ1,
    div_nonneg (div_nonneg (by linarith) h1θ.le) γ0.le, ?_⟩
  have hcγ : G / 2 / (1 - θ) / γ * γ = G / 2 / (1 - θ) := div_mul_cancel₀ _ γ0.ne'
  have e1 : exp (γ * log (2 * exp (G / 2 / (1 - θ) / γ + ε))) =
      exp (γ * (log 2 + ε)) * exp (G / 2 / (1 - θ) / γ * γ) := by
    rw [log_mul two_ne_zero (exp_pos _).ne', log_exp, ← exp_add]
    congr 1
    ring
  rw [e1, hcγ]
  have hX := add_one_le_exp (G / 2 / (1 - θ))
  have k : G / 2 + (1 - θ) ≤ (1 - θ) * exp (G / 2 / (1 - θ)) := by
    have m := mul_le_mul_of_nonneg_left hX h1θ.le
    rw [mul_add, mul_div_cancel₀ _ h1θ.ne', mul_one] at m
    exact m
  have hb : 0 ≤ (exp (γ * (log 2 + ε)) * exp (G / 2 / (1 - θ)) + 1) / 2 := by positivity
  calc F * ((exp (γ * (log 2 + ε)) * exp (G / 2 / (1 - θ)) + 1) / 2)
      ≤ G * ((exp (γ * (log 2 + ε)) * exp (G / 2 / (1 - θ)) + 1) / 2) :=
        mul_le_mul_of_nonneg_right FG hb
    _ = θ * exp (G / 2 / (1 - θ)) + G / 2 := by
        rw [hθ]
        ring
    _ < exp (G / 2 / (1 - θ)) := by linarith

/-- For every `F < 2` and `0 ≤ ε ≤ 1` some table `exp (c |t| + ε t²)` at the orders
`-1, -γ, 0, γ, 1` admits no fit within factor `F` by finitely many atoms. -/
theorem table_no_fit {F ε : ℝ} (hF : F < 2) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∃ γ c : ℝ, 0 < γ ∧ γ < 1 ∧ 0 ≤ c ∧
      ∀ (κ : Type u) [Fintype κ] (a x : κ → ℝ), (∀ k, 0 ≤ a k) → (∀ k, 0 < x k) →
        ¬ ∀ j, table γ c ε j ≤ ∑ k, a k * x k ^ orders γ j ∧
          ∑ k, a k * x k ^ orders γ j ≤ F * table γ c ε j := by
  obtain ⟨γ, c, g0, g1, hc, key⟩ := parameters hF hε1
  refine ⟨γ, c, g0, g1, hc, ?_⟩
  intro κ _ a x ha hx h
  obtain ⟨F1, b⟩ := fit_forces g0 g1 hc hε0 ha hx h
  have up := curve_upper g0.le (one_le_exp (by linarith : (0:ℝ) ≤ c + ε))
  have v : exp (c * γ) ≤ exp (c * γ + ε * γ ^ 2) :=
    exp_le_exp.mpr (le_add_of_nonneg_right (mul_nonneg hε0 (sq_nonneg γ)))
  have w := mul_le_mul_of_nonneg_left up (by linarith : (0:ℝ) ≤ F)
  linarith

/-- **The factor two of `MomentApproximation.two` is optimal.** For every `F < 2` there is a
five-entry table with strictly increasing orders and positive, (strictly) log-convex values that
no nonnegative combination of finitely many powers matches within the factor `F`. -/
theorem two_optimal {F : ℝ} (hF : F < 2) :
    ∃ s M : Fin 5 → ℝ, StrictMono s ∧ (∀ i, 0 < M i) ∧
      OrderedSlopes s (fun i => log (M i)) ∧ StrictSlopes s (fun i => log (M i)) ∧
      ∀ (κ : Type u) [Fintype κ] (a x : κ → ℝ), (∀ k, 0 ≤ a k) → (∀ k, 0 < x k) →
        ¬ ∀ j, M j ≤ ∑ k, a k * x k ^ s j ∧ ∑ k, a k * x k ^ s j ≤ F * M j := by
  obtain ⟨γ, c, g0, g1, hc, h⟩ := table_no_fit hF zero_le_one le_rfl
  exact ⟨orders γ, table γ c 1, orders_strictMono g0 g1, fun _ => exp_pos _,
    table_ordered g0 g1 hc zero_le_one, table_strict g0 g1 hc one_pos, h⟩

/-- **The obstruction at a fixed ratio `γ`.** If for every `c ≥ 0` the table `e^{c |t|}` (that
is `r^|t|` with `r = e^c`) at the orders `-1, -γ, 0, γ, 1` admits a fit within factor `F` by
finitely many atoms, then `F ≥ 2^{1-γ}`. -/
theorem limit_bound {γ F : ℝ} (g0 : 0 < γ) (g1 : γ < 1)
    (H : ∀ c : ℝ, 0 ≤ c → ∃ (n : ℕ) (a x : Fin n → ℝ), (∀ k, 0 ≤ a k) ∧ (∀ k, 0 < x k) ∧
      ∀ j, table γ c 0 j ≤ ∑ k, a k * x k ^ orders γ j ∧
        ∑ k, a k * x k ^ orders γ j ≤ F * table γ c 0 j) :
    (2 : ℝ) ^ (1 - γ) ≤ F := by
  have step : ∀ c : ℝ, 0 ≤ c →
      1 ≤ F ∧ exp (c * γ) ≤ F * ((2 ^ γ * exp (c * γ) + 1) / 2) := by
    intro c hc
    obtain ⟨n, a, x, ha, hx, h⟩ := H c hc
    obtain ⟨F1, b⟩ := fit_forces g0 g1 hc le_rfl ha hx h
    simp only [zero_mul, add_zero] at b
    have up := curve_upper g0.le (one_le_exp hc)
    have e : exp (γ * log (2 * exp c)) = 2 ^ γ * exp (c * γ) := by
      rw [log_mul two_ne_zero (exp_pos c).ne', log_exp, rpow_def_of_pos two_pos, ← exp_add]
      congr 1
      ring
    rw [e] at up
    exact ⟨F1, b.trans (mul_le_mul_of_nonneg_left up (by linarith))⟩
  obtain ⟨F1, -⟩ := step 0 le_rfl
  refine not_lt.mp fun hF => ?_
  have p2 : 0 < (2 : ℝ) ^ γ := rpow_pos_of_pos two_pos γ
  have hu : F * 2 ^ γ < 2 :=
    calc F * 2 ^ γ < 2 ^ (1 - γ) * 2 ^ γ := mul_lt_mul_of_pos_right hF p2
      _ = 2 := by rw [← rpow_add two_pos, sub_add_cancel, rpow_one]
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = F / (2 - F * 2 ^ γ) := ⟨_, rfl⟩
  have hK2 : K * (2 - F * 2 ^ γ) = F := by
    rw [hK]
    exact div_mul_cancel₀ F (sub_pos.mpr hu).ne'
  have K0 : 0 ≤ K := by
    rw [hK]
    exact div_nonneg (by linarith) (sub_pos.mpr hu).le
  obtain ⟨-, b⟩ := step (K / γ) (div_nonneg K0 g0.le)
  rw [div_mul_cancel₀ K g0.ne'] at b
  have hKe := add_one_le_exp K
  nlinarith [mul_nonneg (sub_nonneg.mpr hKe) (sub_pos.mpr hu).le]

/-- **The best factor for five-entry tables.** Every table of five strictly increasing orders and
positive values with `OrderedSlopes` admits a fit `Mⱼ < ∑ᵢ aᵢ xᵢ^(sⱼ) < F Mⱼ` by at most five
atoms exactly when `F ≥ 2`. The direction `←` is `MomentApproximation.two`; the direction `→` is
`two_optimal`, which excludes even non-strict fits by any finite number of atoms. -/
theorem factor_iff (F : ℝ) :
    (∀ s M : Fin 5 → ℝ, StrictMono s → (∀ i, 0 < M i) →
      OrderedSlopes s (fun i => log (M i)) →
        ∃ a x : Fin 5 → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 < x i) ∧
          ∀ j, M j < ∑ i, a i * x i ^ s j ∧ ∑ i, a i * x i ^ s j < F * M j) ↔ 2 ≤ F := by
  constructor
  · intro H
    refine not_lt.mp fun hF => ?_
    obtain ⟨s, M, p, u, h, -, no⟩ := two_optimal.{0} hF
    obtain ⟨a, x, ha, hx, fit⟩ := H s M p u h
    exact no (Fin 5) a x ha hx fun j => ⟨(fit j).1.le, (fit j).2.le⟩
  · intro hF s M p u h
    obtain ⟨a, x, ha, hx, fit⟩ := MomentApproximation.two p u h
    exact ⟨a, x, ha, hx, fun j =>
      ⟨(fit j).1, (fit j).2.trans_le (mul_le_mul_of_nonneg_right hF (u j).le)⟩⟩

end
end Theory.MomentSharp
