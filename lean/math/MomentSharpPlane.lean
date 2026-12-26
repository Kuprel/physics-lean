import math.MomentSharpSpread
import math.MomentApproximation

/-!
# No universal tolerance for two-variable ratio readings

In one variable `MomentApproximation.two` and `three_fifths` give universal constants for ratio
readings of log-convex tables. This module shows that nothing of the kind survives in two
variables, for the data of sketch 3 in `ads_cft_handoff.md`.

Take the probe points `v₀ = 0` and `vᵢ = (i, 1)` for `1 ≤ i ≤ n` (`vec`), and the data
`F(v) = exp (T ‖v‖)` with the Euclidean length `‖v‖ = √(v₁² + v₂²)` (`data`, `length`). The
readings are `F(vᵢ + vⱼ)/F(vⱼ)` for `1 ≤ i ≤ n` and `0 ≤ j ≤ n` (`reading`; `j = 0` gives
`F(vᵢ)/F(0)`). A fit (`Fits δ T n a x y g`) uses moments of finitely many atoms with weights
`aₖ ≥ 0` at points `(xₖ, yₖ)` of the open positive quadrant,
`L(v) = ∑ₖ aₖ xₖ^{v₁} yₖ^{v₂}` (`moment`), and one real gain `gᵢ` for each `i`, shared by all
`j`, and asks `(1-δ) F(vᵢ+vⱼ)/F(vⱼ) ≤ gᵢ L(vᵢ+vⱼ)/L(vⱼ) ≤ (1+δ) F(vᵢ+vⱼ)/F(vⱼ)` for every pair.

`no_universal`: for every `δ < 1` there are `n` and `T > 0` such that no such fit exists, whatever
the number of atoms and the gains.

Proof (sketch 3). Removing the gain between `j = 0` and `j` bounds
`Gᵢⱼ = L(0) L(vᵢ+vⱼ)/(L(vᵢ) L(vⱼ))` by `w e^{T dᵢⱼ}`, with `w = (1+δ)/(1-δ)` and
`dᵢⱼ = ‖vᵢ+vⱼ‖ - ‖vᵢ‖ - ‖vⱼ‖` (`cross_ratio`). Here `dᵢᵢ = 0` and `dᵢⱼ < 0` for `i ≠ j`, since
`vᵢ, vⱼ` are not parallel (`defect_neg`). For moments, `∑ᵢⱼ Gᵢⱼ ≥ n²` (`gram`): the matrix
`G` minus the all-ones matrix is a covariance matrix; the Lean proof is the Cauchy–Schwarz
inequality `(∑ₖ aₖ Zₖ)² ≤ (∑ₖ aₖ)(∑ₖ aₖ Zₖ²)` with `Zₖ = ∑ᵢ xₖ^{vᵢ₁} yₖ^{vᵢ₂} / L(vᵢ)`. Taking
`n > w` and `T` large makes `∑ᵢⱼ w e^{T dᵢⱼ} < n²`.

What the data do satisfy (`data_pos`, `log_data_convex`, `line_slopes`): `F` is positive and
`log F = T ‖·‖` is convex on the plane for `T ≥ 0`; hence along every line `t ↦ p + t d`, at any
strictly increasing orders, the values satisfy the one-variable hypothesis `OrderedSlopes` of
`MomentApproximation.two`, so `two` applies to the values on each line separately. The
case `δ = 0` of `no_universal`, with all gains `1`, shows that for suitable `n` and `T` the data
are not moments of finitely many atoms at these probe points. The module says nothing about fits
that use more than one gain per `i`, other probe points, or measures with infinitely many atoms.
-/
namespace Theory.MomentSharp
noncomputable section
set_option autoImplicit false

open Real Finset Filter Topology
open MomentApproximation (OrderedSlopes)

universe u

/-- The Euclidean length on the plane `ℝ × ℝ` (Mathlib's norm on `ℝ × ℝ` is the sup norm). -/
def length (v : ℝ × ℝ) : ℝ := √(v.1 ^ 2 + v.2 ^ 2)

/-- The data `F(v) = exp (T ‖v‖)`, with the Euclidean length. -/
def data (T : ℝ) (v : ℝ × ℝ) : ℝ := exp (T * length v)

/-- The probe points: `vec 0 = 0` and `vec i = (i, 1)` for `i ≥ 1`. -/
def vec (i : ℕ) : ℝ × ℝ := if i = 0 then 0 else ((i : ℝ), 1)

/-- Moments of finitely many atoms in the open positive quadrant: weights `a k` at the points
`(x k, y k)`, at the two-variable order `v`. -/
def moment {κ : Type*} [Fintype κ] (a x y : κ → ℝ) (v : ℝ × ℝ) : ℝ :=
  ∑ k, a k * (x k ^ v.1 * y k ^ v.2)

/-- The true reading `F(vᵢ + vⱼ) / F(vⱼ)`. -/
def reading (T : ℝ) (i j : ℕ) : ℝ := data T (vec i + vec j) / data T (vec j)

/-- A fit of all readings `F(vᵢ + vⱼ)/F(vⱼ)`, `1 ≤ i ≤ n`, `0 ≤ j ≤ n`, by moments of atoms,
with one gain `g i` for each `i` (shared by all `j`) and relative error `δ`. -/
def Fits (δ T : ℝ) (n : ℕ) {κ : Type*} [Fintype κ] (a x y : κ → ℝ) (g : ℕ → ℝ) : Prop :=
  ∀ i ∈ Icc 1 n, ∀ j ∈ range (n + 1),
    (1 - δ) * reading T i j ≤ g i * (moment a x y (vec i + vec j) / moment a x y (vec j)) ∧
      g i * (moment a x y (vec i + vec j) / moment a x y (vec j)) ≤ (1 + δ) * reading T i j

/-- The exponent `‖vᵢ + vⱼ‖ - ‖vᵢ‖ - ‖vⱼ‖` of the gain-free ratio of readings. -/
def defect (i j : ℕ) : ℝ := length (vec i + vec j) - length (vec i) - length (vec j)

/-! ### The Euclidean length -/

theorem length_zero : length 0 = 0 := by
  simp [length]

theorem length_add_le (u w : ℝ × ℝ) : length (u + w) ≤ length u + length w := by
  unfold length
  rw [Prod.fst_add, Prod.snd_add, sqrt_le_left (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))]
  have su := sq_sqrt (show (0:ℝ) ≤ u.1 ^ 2 + u.2 ^ 2 by positivity)
  have sw := sq_sqrt (show (0:ℝ) ≤ w.1 ^ 2 + w.2 ^ 2 by positivity)
  have cs : u.1 * w.1 + u.2 * w.2 ≤ √(u.1 ^ 2 + u.2 ^ 2) * √(w.1 ^ 2 + w.2 ^ 2) := by
    rw [← sqrt_mul (show (0:ℝ) ≤ u.1 ^ 2 + u.2 ^ 2 by positivity)]
    exact le_sqrt_of_sq_le (by nlinarith [sq_nonneg (u.1 * w.2 - u.2 * w.1)])
  nlinarith [cs, su, sw]

/-- The strict triangle inequality for non-parallel vectors. -/
theorem length_add_lt {u w : ℝ × ℝ} (h : u.1 * w.2 ≠ u.2 * w.1) :
    length (u + w) < length u + length w := by
  have hs : 0 < (u.1 * w.2 - u.2 * w.1) ^ 2 := sq_pos_iff.mpr (sub_ne_zero.mpr h)
  unfold length
  rw [Prod.fst_add, Prod.snd_add]
  have su := sq_sqrt (show (0:ℝ) ≤ u.1 ^ 2 + u.2 ^ 2 by positivity)
  have sw := sq_sqrt (show (0:ℝ) ≤ w.1 ^ 2 + w.2 ^ 2 by positivity)
  have st := sq_sqrt (show (0:ℝ) ≤ (u.1 + w.1) ^ 2 + (u.2 + w.2) ^ 2 by positivity)
  have cs : u.1 * w.1 + u.2 * w.2 < √(u.1 ^ 2 + u.2 ^ 2) * √(w.1 ^ 2 + w.2 ^ 2) := by
    rw [← sqrt_mul (show (0:ℝ) ≤ u.1 ^ 2 + u.2 ^ 2 by positivity)]
    exact lt_sqrt_of_sq_lt (by nlinarith)
  refine lt_of_pow_lt_pow_left₀ 2 (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) ?_
  nlinarith [cs, su, sw, st]

theorem length_double (v : ℝ × ℝ) : length (v + v) = 2 * length v := by
  unfold length
  rw [Prod.fst_add, Prod.snd_add,
    show (v.1 + v.1) ^ 2 + (v.2 + v.2) ^ 2 = 2 ^ 2 * (v.1 ^ 2 + v.2 ^ 2) by ring,
    sqrt_mul (show (0:ℝ) ≤ 2 ^ 2 by norm_num), sqrt_sq (show (0:ℝ) ≤ 2 by norm_num)]

theorem length_smul (c : ℝ) (v : ℝ × ℝ) : length (c • v) = |c| * length v := by
  unfold length
  rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul,
    show (c * v.1) ^ 2 + (c * v.2) ^ 2 = c ^ 2 * (v.1 ^ 2 + v.2 ^ 2) by ring,
    sqrt_mul (sq_nonneg c), sqrt_sq_eq_abs]

theorem length_convex : ConvexOn ℝ Set.univ length := by
  refine ⟨convex_univ, fun u _ w _ a b ha hb _ => ?_⟩
  calc length (a • u + b • w) ≤ length (a • u) + length (b • w) := length_add_le _ _
    _ = a • length u + b • length w := by
      rw [length_smul, length_smul, abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul,
        smul_eq_mul]

/-! ### What the data satisfy -/

theorem data_pos (T : ℝ) (v : ℝ × ℝ) : 0 < data T v := exp_pos _

/-- `log F = T ‖·‖` is convex on the plane for `T ≥ 0`. -/
theorem log_data_convex {T : ℝ} (hT : 0 ≤ T) :
    ConvexOn ℝ Set.univ (fun v => log (data T v)) := by
  have h : (fun v => log (data T v)) = fun v => T • length v := by
    funext v
    rw [data, log_exp, smul_eq_mul]
  rw [h]
  exact length_convex.smul hT

/-- Along every line `t ↦ p + t d`, the logarithm of the data is convex in `t`. -/
theorem line_convex {T : ℝ} (hT : 0 ≤ T) (p d : ℝ × ℝ) :
    ConvexOn ℝ Set.univ (fun t : ℝ => log (data T (p + t • d))) := by
  refine ⟨convex_univ, fun t _ r _ a b ha hb hab => ?_⟩
  have h := (log_data_convex hT).2 (Set.mem_univ (p + t • d)) (Set.mem_univ (p + r • d))
    ha hb hab
  obtain rfl : b = 1 - a := by linarith
  have e : p + (a • t + (1 - a) • r) • d = a • (p + t • d) + (1 - a) • (p + r • d) := by
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      ring
  show log (data T (p + (a • t + (1 - a) • r) • d)) ≤
    a • log (data T (p + t • d)) + (1 - a) • log (data T (p + r • d))
  rw [e]
  exact h

/-- **The one-variable hypothesis holds on every line.** At any strictly increasing orders `s`,
the values `F(p + sᵢ d)` satisfy `OrderedSlopes`, the hypothesis of `MomentApproximation.two`. -/
theorem line_slopes {T : ℝ} (hT : 0 ≤ T) (p d : ℝ × ℝ) {ι : Type*} [LinearOrder ι] [Fintype ι]
    {s : ι → ℝ} (hs : StrictMono s) :
    OrderedSlopes s (fun i => log (data T (p + s i • d))) := by
  intro i j k hij hjk
  exact (line_convex hT p d).slope_mono_adjacent (Set.mem_univ _) (Set.mem_univ _) (hs hij)
    (hs hjk)

/-! ### The probe points -/

theorem vec_zero : vec 0 = 0 := ite_eq_left rfl

theorem vec_ne {i : ℕ} (hi : i ≠ 0) : vec i = ((i : ℝ), 1) := ite_eq_right hi

theorem defect_self (i : ℕ) : defect i i = 0 := by
  rw [defect, length_double]
  ring

theorem defect_neg {i j : ℕ} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) : defect i j < 0 := by
  have h := length_add_lt (u := vec i) (w := vec j) (by
    rw [vec_ne hi, vec_ne hj]
    simpa using hij)
  unfold defect
  linarith

theorem reading_pos (T : ℝ) (i j : ℕ) : 0 < reading T i j :=
  div_pos (data_pos _ _) (data_pos _ _)

/-- The gain-free ratio of two readings with the same `i`. -/
theorem reading_ratio (T : ℝ) (i j : ℕ) :
    reading T i j / reading T i 0 = exp (T * defect i j) := by
  unfold reading data defect
  rw [vec_zero, add_zero, length_zero, mul_zero, exp_zero, div_one, ← exp_sub, ← exp_sub]
  congr 1
  ring

/-! ### Moments in two variables -/

section moments

variable {κ : Type*} [Fintype κ] {a x y : κ → ℝ}

theorem moment_zero (a x y : κ → ℝ) : moment a x y 0 = ∑ k, a k := by
  simp [moment]

theorem moment_nonneg (ha : ∀ k, 0 ≤ a k) (hx : ∀ k, 0 < x k) (hy : ∀ k, 0 < y k)
    (v : ℝ × ℝ) : 0 ≤ moment a x y v :=
  sum_nonneg fun k _ =>
    mul_nonneg (ha k) (mul_pos (rpow_pos_of_pos (hx k) _) (rpow_pos_of_pos (hy k) _)).le

theorem moment_pos (ha : ∀ k, 0 ≤ a k) (hx : ∀ k, 0 < x k) (hy : ∀ k, 0 < y k)
    (h : 0 < moment a x y 0) (v : ℝ × ℝ) : 0 < moment a x y v := by
  rw [moment_zero] at h
  obtain ⟨k, -, hk⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => (0:ℝ)) (g := a)
    (by simpa using h)
  unfold moment
  exact lt_of_lt_of_le (mul_pos hk (mul_pos (rpow_pos_of_pos (hx k) _) (rpow_pos_of_pos (hy k) _)))
    (single_le_sum (f := fun j => a j * (x j ^ v.1 * y j ^ v.2))
      (fun j _ => mul_nonneg (ha j)
        (mul_pos (rpow_pos_of_pos (hx j) _) (rpow_pos_of_pos (hy j) _)).le) (mem_univ k))

theorem moment_add (hx : ∀ k, 0 < x k) (hy : ∀ k, 0 < y k) (u w : ℝ × ℝ) :
    moment a x y (u + w) =
      ∑ k, a k * ((x k ^ u.1 * y k ^ u.2) * (x k ^ w.1 * y k ^ w.2)) := by
  unfold moment
  refine sum_congr rfl fun k _ => ?_
  rw [Prod.fst_add, Prod.snd_add, rpow_add (hx k), rpow_add (hy k)]
  ring

end moments

/-- The Cauchy–Schwarz step behind `gram`, for weights `a k ≥ 0` and features `P k i`:
with `L i = ∑ₖ aₖ Pₖᵢ > 0`, `m = ∑ₖ aₖ` and `N i j = ∑ₖ aₖ Pₖᵢ Pₖⱼ`, the sum of
`m N i j / (L i L j)` over `i, j ∈ s` is at least `(#s)²`. -/
theorem gram_abstract {κ ι : Type*} [Fintype κ] (s : Finset ι) (a : κ → ℝ) (P : κ → ι → ℝ)
    (m : ℝ) (L : ι → ℝ) (N : ι → ι → ℝ) (ha : ∀ k, 0 ≤ a k) (hm : m = ∑ k, a k)
    (hL : ∀ i ∈ s, L i = ∑ k, a k * P k i) (hL0 : ∀ i ∈ s, 0 < L i)
    (hN : ∀ i ∈ s, ∀ j ∈ s, N i j = ∑ k, a k * (P k i * P k j)) :
    (s.card : ℝ) ^ 2 ≤ ∑ i ∈ s, ∑ j ∈ s, m * N i j / (L i * L j) := by
  have one : ∑ k, a k * ∑ i ∈ s, P k i / L i = s.card := by
    calc ∑ k, a k * ∑ i ∈ s, P k i / L i = ∑ k, ∑ i ∈ s, a k * P k i / L i := by
          refine sum_congr rfl fun k _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun i _ => ?_
          ring
      _ = ∑ i ∈ s, ∑ k, a k * P k i / L i := sum_comm
      _ = ∑ i ∈ s, (1 : ℝ) := by
          refine sum_congr rfl fun i hi => ?_
          rw [← sum_div, ← hL i hi, div_self (hL0 i hi).ne']
      _ = s.card := by rw [sum_const, nsmul_eq_mul, mul_one]
  have two : ∑ i ∈ s, ∑ j ∈ s, m * N i j / (L i * L j) =
      m * ∑ k, a k * (∑ i ∈ s, P k i / L i) ^ 2 := by
    calc ∑ i ∈ s, ∑ j ∈ s, m * N i j / (L i * L j)
        = m * ∑ i ∈ s, ∑ j ∈ s, ∑ k, a k * ((P k i / L i) * (P k j / L j)) := by
          rw [mul_sum]
          refine sum_congr rfl fun i hi => ?_
          rw [mul_sum]
          refine sum_congr rfl fun j hj => ?_
          rw [hN i hi j hj, mul_div_assoc, sum_div]
          congr 1
          refine sum_congr rfl fun k _ => ?_
          ring
      _ = m * ∑ k, ∑ i ∈ s, ∑ j ∈ s, a k * ((P k i / L i) * (P k j / L j)) := by
          congr 1
          calc ∑ i ∈ s, ∑ j ∈ s, ∑ k, a k * ((P k i / L i) * (P k j / L j))
              = ∑ i ∈ s, ∑ k, ∑ j ∈ s, a k * ((P k i / L i) * (P k j / L j)) :=
                sum_congr rfl fun i _ => sum_comm
            _ = ∑ k, ∑ i ∈ s, ∑ j ∈ s, a k * ((P k i / L i) * (P k j / L j)) := sum_comm
      _ = m * ∑ k, a k * (∑ i ∈ s, P k i / L i) ^ 2 := by
          congr 1
          refine sum_congr rfl fun k _ => ?_
          rw [sq, sum_mul_sum, mul_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum]
  rw [two, ← one, hm]
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun k _ => ha k)
    (fun k _ => mul_nonneg (ha k) (sq_nonneg _)) (fun k _ => le_of_eq (by ring))

/-- **Moment matrices dominate the all-ones matrix in total.** For moments of finitely many
atoms with `L(0) > 0` and any finite family of orders `u i`,
`∑ᵢⱼ L(0) L(uᵢ + uⱼ) / (L(uᵢ) L(uⱼ)) ≥ (#s)²`. -/
theorem gram {κ ι : Type*} [Fintype κ] {a x y : κ → ℝ} (s : Finset ι) (u : ι → ℝ × ℝ)
    (ha : ∀ k, 0 ≤ a k) (hx : ∀ k, 0 < x k) (hy : ∀ k, 0 < y k) (h0 : 0 < moment a x y 0) :
    (s.card : ℝ) ^ 2 ≤ ∑ i ∈ s, ∑ j ∈ s,
      moment a x y 0 * moment a x y (u i + u j) / (moment a x y (u i) * moment a x y (u j)) :=
  gram_abstract s a (fun k i => x k ^ (u i).1 * y k ^ (u i).2) _ (fun i => moment a x y (u i))
    (fun i j => moment a x y (u i + u j)) ha (moment_zero a x y) (fun _ _ => rfl)
    (fun i _ => moment_pos ha hx hy h0 (u i)) (fun i _ j _ => moment_add hx hy (u i) (u j))

/-- Removing the gain between the readings `(i, 0)` and `(i, j)`. -/
theorem cross_ratio {δ P Q m Li Lj Lij g : ℝ} (hδ : δ < 1) (hP : 0 < P) (hm : 0 < m)
    (hi : 0 < Li) (hj : 0 < Lj) (hij : 0 ≤ Lij) (lo : (1 - δ) * P ≤ g * (Li / m))
    (up : g * (Lij / Lj) ≤ (1 + δ) * Q) :
    m * Lij / (Li * Lj) ≤ (1 + δ) / (1 - δ) * (Q / P) := by
  have c := gain_cross (div_pos hi hm).le (div_nonneg hij hj.le) lo up
  have hK : 0 < (1 - δ) * P := mul_pos (by linarith) hP
  have hA : Lij / Lj ≤ (1 + δ) * Q * (Li / m) / ((1 - δ) * P) := by
    rw [le_div_iff₀ hK]
    linarith [c]
  have one : Li / m * (m / Li) = 1 := by
    rw [div_mul_div_comm, mul_comm Li m, div_self (mul_pos hm hi).ne']
  calc m * Lij / (Li * Lj) = Lij / Lj * (m / Li) := by ring
    _ ≤ (1 + δ) * Q * (Li / m) / ((1 - δ) * P) * (m / Li) :=
        mul_le_mul_of_nonneg_right hA (div_pos hm hi).le
    _ = (1 + δ) * Q / ((1 - δ) * P) * (Li / m * (m / Li)) := by ring
    _ = (1 + δ) / (1 - δ) * (Q / P) := by
        rw [one, mul_one, div_mul_div_comm]

/-- **No universal tolerance in two variables.** For every `δ < 1` there are `n` and `T > 0`
such that the readings `F(vᵢ + vⱼ)/F(vⱼ)` (`1 ≤ i ≤ n`, `0 ≤ j ≤ n`) of `F(v) = exp (T ‖v‖)`
at `vᵢ = (i, 1)`, `v₀ = 0` admit no fit by moments of finitely many atoms in the positive
quadrant with one gain per `i` and relative error `δ`. -/
theorem no_universal {δ : ℝ} (hδ : δ < 1) :
    ∃ (n : ℕ) (T : ℝ), 0 < T ∧ ∀ (κ : Type u) [Fintype κ] (a x y : κ → ℝ) (g : ℕ → ℝ),
      (∀ k, 0 ≤ a k) → (∀ k, 0 < x k) → (∀ k, 0 < y k) → ¬ Fits δ T n a x y g := by
  have hd : 0 < 1 - δ := by linarith
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (1 + δ) / (1 - δ) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊w⌋₊ + 1 := ⟨_, rfl⟩
  have hnw : w < n := by
    rw [hn, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one w
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have lim : Tendsto (fun T : ℝ => ∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 n, w * exp (T * defect i j))
      atTop (𝓝 (∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 n, if i = j then w else 0)) := by
    refine tendsto_finsetSum _ fun i hi => tendsto_finsetSum _ fun j hj => ?_
    by_cases hij : i = j
    · rw [ite_eq_left hij, hij, defect_self]
      simp only [mul_zero, exp_zero, mul_one]
      exact tendsto_const_nhds
    · rw [ite_eq_right hij]
      have hi0 : i ≠ 0 := by
        have := (mem_Icc.mp hi).1
        omega
      have hj0 : j ≠ 0 := by
        have := (mem_Icc.mp hj).1
        omega
      have h1 : Tendsto (fun T : ℝ => T * defect i j) atTop atBot :=
        tendsto_id.atTop_mul_const_of_neg (defect_neg hi0 hj0 hij)
      have h2 := (tendsto_exp_atBot.comp h1).const_mul w
      rw [mul_zero] at h2
      exact h2
  have sumeq : (∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 n, if i = j then w else 0) = n * w := by
    calc (∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 n, if i = j then w else 0) = ∑ i ∈ Icc 1 n, w :=
          sum_congr rfl fun i hi => by rw [sum_ite_eq, ite_eq_left hi]
      _ = n * w := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  rw [sumeq] at lim
  have hlt : (n : ℝ) * w < (n : ℝ) ^ 2 := by
    rw [sq]
    exact mul_lt_mul_of_pos_left hnw hn0
  obtain ⟨T, hE, hT⟩ := ((lim.eventually (gt_mem_nhds hlt)).and (eventually_gt_atTop 0)).exists
  have hE' : ∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 n, w * exp (T * defect i j) < (n : ℝ) ^ 2 := hE
  refine ⟨n, T, hT, ?_⟩
  intro κ _ a x y g ha hx hy hfit
  have h1n : 1 ∈ Icc 1 n := mem_Icc.mpr ⟨le_rfl, hn1⟩
  have h0r : 0 ∈ range (n + 1) := mem_range.mpr (Nat.succ_pos n)
  have h0 : 0 < moment a x y 0 := by
    rcases (moment_nonneg ha hx hy 0).lt_or_eq with h | h
    · exact h
    · exfalso
      have k := (hfit 1 h1n 0 h0r).1
      rw [vec_zero, add_zero, ← h, div_zero, mul_zero] at k
      have : 0 < (1 - δ) * reading T 1 0 := mul_pos hd (reading_pos T 1 0)
      linarith
  have key : ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n,
      moment a x y 0 * moment a x y (vec i + vec j) /
        (moment a x y (vec i) * moment a x y (vec j)) ≤ w * exp (T * defect i j) := by
    intro i hi j hj
    have hj' : j ∈ range (n + 1) := mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hj).2)
    have lo := (hfit i hi 0 h0r).1
    have up := (hfit i hi j hj').2
    rw [vec_zero, add_zero] at lo
    have k := cross_ratio hδ (reading_pos T i 0) h0
      (moment_pos ha hx hy h0 (vec i)) (moment_pos ha hx hy h0 (vec j))
      (moment_nonneg ha hx hy _) lo up
    rwa [reading_ratio, ← hw] at k
  have lower := gram (Icc 1 n) vec ha hx hy h0
  rw [Nat.card_Icc, Nat.add_sub_cancel] at lower
  have upper : ∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 n, moment a x y 0 * moment a x y (vec i + vec j) /
      (moment a x y (vec i) * moment a x y (vec j)) ≤
      ∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 n, w * exp (T * defect i j) :=
    sum_le_sum fun i hi => sum_le_sum fun j hj => key i hi j hj
  linarith

end
end Theory.MomentSharp
