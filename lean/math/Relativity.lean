import Mathlib
import math.Irreducible

/-!
# Step 6: a top speed

Page Step 6 says that the relativity principle alone fixes how two observers in steady
relative motion translate each other's measurements, up to one number `K`.

* `K < 0` is impossible.
* `K = 0` is Galileo's rule. There is no top speed.
* `K = 1 / c ^ 2` is Einstein's rule. The top speed is `c`.

Everything here is in one space dimension and one time dimension. A change of frame is
assumed to be linear:

  `x' = A v * x - v * A v * t`,   `t' = C v * x + D v * t`.

The coefficient of `t` in `x'` is forced by what `v` means: the origin of the new frame
moves at velocity `v`. The functions `A`, `C`, `D` are unknown at the start.

Main results:

* `one_parameter_family`: the unknown functions are fixed up to one constant `K`.
* `K_nonneg`: `K < 0` contradicts the relativity principle.
* `galilean_of_K_zero`, `lorentz_of_K_pos`: the two surviving cases.
* `velocity_addition`, `velocity_addition_lt`, `light_speed_invariant`: how velocities combine.
* `light_ray_invariant`, `light_speed_invariant_of_frames`: a signal at speed `c` moves at
  speed `c` in every frame.
* `interval_invariant`, `energy_momentum`: what all observers agree on.
* `energy_momentum_of_frames`, `energy_momentum_lorentz`: `E = γ m c ^ 2`, `p = γ m u` and
  `E ^ 2 = (p c) ^ 2 + (m c ^ 2) ^ 2`, with `γ` from the change of frame and `c ^ 2 = 1 / K`,
  once energy and momentum are defined as `m` times the image of `(0, 1)` (`fourMomentum`).
* `galilean_relativity`, `lorentz_relativity`: both surviving cases really do satisfy the
  hypotheses, so the hypotheses are not empty.

The relativity principle is the structure `Frames.Relativity`. Besides the two fields read off
frame symmetry, it assumes isotropy, reciprocity and closure under composition (see its docstring).
-/

namespace Theory.Relativity

set_option linter.dupNamespace false

open Matrix

/-- A family of linear changes of frame in one space and one time dimension.
`Vel` is the set of velocities a frame can have. The change of frame with velocity `v` sends
the event `(x, t)` to `(A v * x - v * A v * t, C v * x + D v * t)`. -/
structure Frames where
  /-- the velocities that a frame can have -/
  Vel : Set ℝ
  /-- the coefficient of `x` in `x'` -/
  A : ℝ → ℝ
  /-- the coefficient of `x` in `t'` -/
  C : ℝ → ℝ
  /-- the coefficient of `t` in `t'` -/
  D : ℝ → ℝ

/-- The matrix of the change of frame with velocity `v`. It acts on the column `(x, t)`.
The top right entry is `-v * A v` because the origin of the new frame moves at velocity `v`. -/
def Frames.mat (F : Frames) (v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![F.A v, -v * F.A v; F.C v, F.D v]

/-- The relativity principle for a family of changes of frame. No frame is special, no
direction is special, and changes of frame can be undone and chained.

Only `neg_mem` and `exists_ne` are read off frame symmetry directly. The other fields are three further
assumptions, standard in the derivations of Ignatowski, Berzi and Gorini, and Levy-Leblond,
but not written in frame symmetry:
* isotropy (`A_neg`, `C_neg`, `D_neg`): seen in a mirror, the boost `v` is the boost `-v`;
* reciprocity (`inv`): undoing the boost `v` is the boost `-v`;
* closure (`comp`): two changes of frame in a row are again a change of frame. -/
structure Frames.Relativity (F : Frames) : Prop where
  /-- if a frame can move at `v`, a frame can move at `-v` -/
  neg_mem : ∀ v ∈ F.Vel, -v ∈ F.Vel
  /-- some frame moves -/
  exists_ne : ∃ v ∈ F.Vel, v ≠ 0
  /-- isotropy: turning the `x` axis around turns the boost `v` into the boost `-v` -/
  A_neg : ∀ v ∈ F.Vel, F.A (-v) = F.A v
  /-- isotropy, for the coefficient `C` -/
  C_neg : ∀ v ∈ F.Vel, F.C (-v) = -F.C v
  /-- isotropy, for the coefficient `D` -/
  D_neg : ∀ v ∈ F.Vel, F.D (-v) = F.D v
  /-- reciprocity: undoing the boost `v` is the boost `-v` -/
  inv : ∀ v ∈ F.Vel, F.mat v * F.mat (-v) = 1
  /-- two changes of frame in a row are again a change of frame -/
  comp : ∀ u ∈ F.Vel, ∀ v ∈ F.Vel, ∃ w ∈ F.Vel, F.mat u * F.mat v = F.mat w

/-! ### Reading off matrix entries -/

theorem Frames.mat_zero_zero (F : Frames) (v : ℝ) : F.mat v 0 0 = F.A v := by
  simp [Frames.mat]

theorem Frames.mat_zero_one (F : Frames) (v : ℝ) : F.mat v 0 1 = -v * F.A v := by
  simp [Frames.mat]

theorem Frames.mat_one_zero (F : Frames) (v : ℝ) : F.mat v 1 0 = F.C v := by
  simp [Frames.mat]

theorem Frames.mat_one_one (F : Frames) (v : ℝ) : F.mat v 1 1 = F.D v := by
  simp [Frames.mat]

/-- Two 2 by 2 matrices written out entry by entry are equal when their entries are. -/
theorem mat2_ext {a b c d a' b' c' d' : ℝ} (ha : a = a') (hb : b = b') (hc : c = c')
    (hd : d = d') : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ) = !![a', b'; c', d'] := by
  subst ha hb hc hd
  rfl

/-- The four entries of the statement "boost `u` then boost `v` is boost `w`". -/
theorem mat_mul_entries (F : Frames) (u v w : ℝ) (h : F.mat u * F.mat v = F.mat w) :
    F.A u * F.A v + -u * F.A u * F.C v = F.A w ∧
    F.A u * (-v * F.A v) + -u * F.A u * F.D v = -w * F.A w ∧
    F.C u * F.A v + F.D u * F.C v = F.C w ∧
    F.C u * (-v * F.A v) + F.D u * F.D v = F.D w := by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  rw [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  simp only [Frames.mat_zero_zero, Frames.mat_zero_one, Frames.mat_one_zero,
    Frames.mat_one_one] at h00 h01 h10 h11
  exact ⟨h00, h01, h10, h11⟩

/-- The four entries of the statement "boost `v` then boost `-v` changes nothing". -/
theorem inv_entries (F : Frames) (h : F.Relativity) {v : ℝ} (hv : v ∈ F.Vel) :
    F.A v ^ 2 + v * F.A v * F.C v = 1 ∧ v * F.A v * (F.A v - F.D v) = 0 ∧
      F.C v * (F.A v - F.D v) = 0 ∧ v * F.A v * F.C v + F.D v ^ 2 = 1 := by
  have hm := h.inv v hv
  have h00 : (F.mat v * F.mat (-v)) 0 0 = 1 := by rw [hm]; simp
  have h01 : (F.mat v * F.mat (-v)) 0 1 = 0 := by rw [hm]; simp
  have h10 : (F.mat v * F.mat (-v)) 1 0 = 0 := by rw [hm]; simp
  have h11 : (F.mat v * F.mat (-v)) 1 1 = 1 := by rw [hm]; simp
  rw [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  simp only [Frames.mat_zero_zero, Frames.mat_zero_one, Frames.mat_one_zero,
    Frames.mat_one_one, h.A_neg v hv, h.C_neg v hv, h.D_neg v hv] at h00 h01 h10 h11
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination h00
  · linear_combination h01
  · linear_combination h10
  · linear_combination h11

/-- The stretch factor `A v` is never zero. -/
theorem A_ne_zero (F : Frames) (h : F.Relativity) : ∀ v ∈ F.Vel, F.A v ≠ 0 := by
  intro v hv h0
  obtain ⟨e1, -, -, -⟩ := inv_entries F h hv
  rw [h0] at e1
  norm_num at e1

/-- Time and space stretch by the same factor: `D v = A v`. -/
theorem D_eq_A (F : Frames) (h : F.Relativity) : ∀ v ∈ F.Vel, F.D v = F.A v := by
  intro v hv
  obtain ⟨e1, e2, -, e4⟩ := inv_entries F h hv
  have hA : F.A v ≠ 0 := A_ne_zero F h v hv
  by_cases hv0 : v = 0
  · subst hv0
    -- the boost with velocity zero, done twice, must again be a boost
    obtain ⟨w, hw, hmat⟩ := h.comp 0 hv 0 hv
    obtain ⟨c00, c01, -, c11⟩ := mat_mul_entries F 0 0 w hmat
    have hAw : F.A w = 1 := by linear_combination e1 - c00
    have hw0 : w = 0 := by
      have hwA : w * F.A w = 0 := by linear_combination c01
      rw [hAw] at hwA
      linarith
    subst hw0
    have hD0 : F.D 0 = 1 := by linear_combination e4 - c11
    rw [hD0, hAw]
  · have h3 : v * F.A v ≠ 0 := mul_ne_zero hv0 hA
    have h4 : F.A v - F.D v = 0 := (mul_eq_zero.mp e2).resolve_left h3
    linarith

/-- Chaining two boosts in either bookkeeping order gives the same stretch factor.
This is the equation that pins down the coefficient `C`. -/
theorem cross (F : Frames) (h : F.Relativity) {u v : ℝ} (hu : u ∈ F.Vel) (hv : v ∈ F.Vel) :
    u * F.A u * F.C v = v * F.C u * F.A v := by
  obtain ⟨w, hw, hmat⟩ := h.comp u hu v hv
  obtain ⟨c00, -, -, c11⟩ := mat_mul_entries F u v w hmat
  rw [D_eq_A F h u hu, D_eq_A F h v hv, D_eq_A F h w hw] at c11
  linear_combination c11 - c00

/-- **Step 6, the one-parameter family.** The relativity principle fixes every change of frame
up to one constant `K`. The change of frame with velocity `v` is
`x' = γ (x - v t)`, `t' = γ (t - K v x)`, with `γ ^ 2 * (1 - K v ^ 2) = 1`.
Nothing about light was assumed. -/
theorem one_parameter_family (F : Frames) (h : F.Relativity) :
    ∃ K : ℝ, ∀ v ∈ F.Vel, F.D v = F.A v ∧ F.C v = -K * v * F.A v ∧
      F.A v ^ 2 * (1 - K * v ^ 2) = 1 := by
  obtain ⟨v₀, hv₀, hv₀ne⟩ := h.exists_ne
  have hA₀ : F.A v₀ ≠ 0 := A_ne_zero F h v₀ hv₀
  refine ⟨-F.C v₀ / (v₀ * F.A v₀), fun v hv => ?_⟩
  have hC : F.C v = -(-F.C v₀ / (v₀ * F.A v₀)) * v * F.A v := by
    have hcross := cross F h hv₀ hv
    field_simp
    linear_combination hcross
  refine ⟨D_eq_A F h v hv, hC, ?_⟩
  obtain ⟨e1, -, -, -⟩ := inv_entries F h hv
  linear_combination e1 - v * F.A v * hC

/-- The stretch factor obeys `γ ^ 2 * (1 - K v ^ 2) = 1` for any `K` that describes the family. -/
theorem A_sq (F : Frames) (h : F.Relativity) (K : ℝ)
    (hK : ∀ v ∈ F.Vel, F.C v = -K * v * F.A v) {v : ℝ} (hv : v ∈ F.Vel) :
    F.A v ^ 2 * (1 - K * v ^ 2) = 1 := by
  obtain ⟨e1, -, -, -⟩ := inv_entries F h hv
  linear_combination e1 - v * F.A v * hK v hv

/-- The stretch factor of two boosts in a row. -/
theorem A_comp (F : Frames) (K : ℝ)
    (hK : ∀ v ∈ F.Vel, F.C v = -K * v * F.A v) {u v w : ℝ} (hv : v ∈ F.Vel)
    (hmat : F.mat u * F.mat v = F.mat w) : F.A w = F.A u * F.A v * (1 + K * u * v) := by
  obtain ⟨c00, -, -, -⟩ := mat_mul_entries F u v w hmat
  rw [hK v hv] at c00
  linear_combination -c00

/-- **Step 6, adding velocities.** If boost `u` followed by boost `v` is boost `w`, then
`w * (1 + K u v) = u + v`. For `K = 0` velocities simply add. For `K = 1 / c ^ 2` this is
Einstein's rule `w = (u + v) / (1 + u v / c ^ 2)`. -/
theorem velocity_addition (F : Frames) (h : F.Relativity) (K : ℝ)
    (hK : ∀ v ∈ F.Vel, F.C v = -K * v * F.A v) {u v w : ℝ} (hu : u ∈ F.Vel) (hv : v ∈ F.Vel)
    (hmat : F.mat u * F.mat v = F.mat w) : w * (1 + K * u * v) = u + v := by
  have hAw := A_comp F K hK hv hmat
  obtain ⟨-, c01, -, -⟩ := mat_mul_entries F u v w hmat
  rw [D_eq_A F h v hv] at c01
  have hAu := A_ne_zero F h u hu
  have hAv := A_ne_zero F h v hv
  have hw' : w * F.A w = (u + v) * (F.A u * F.A v) := by linear_combination c01
  rw [hAw] at hw'
  have h0 : (w * (1 + K * u * v) - (u + v)) * (F.A u * F.A v) = 0 := by
    linear_combination hw'
  rcases mul_eq_zero.mp h0 with h1 | h1
  · linarith
  · exact absurd h1 (mul_ne_zero hAu hAv)

/-- **Step 6, `K < 0` is impossible.** Suppose a change of frame never turns the `x` axis
around (`A v > 0`). Then the constant `K` cannot be negative. With `K < 0`, repeating one boost
often enough would produce a change of frame that does turn the axis around. -/
theorem K_nonneg (F : Frames) (h : F.Relativity) (hpos : ∀ v ∈ F.Vel, 0 < F.A v) (K : ℝ)
    (hK : ∀ v ∈ F.Vel, F.C v = -K * v * F.A v) : 0 ≤ K := by
  by_contra hneg
  replace hneg : K < 0 := not_le.mp hneg
  obtain ⟨v₁, hv₁, hv₁ne⟩ := h.exists_ne
  -- a frame that moves to the right
  obtain ⟨v₀, hv₀, hv₀pos⟩ : ∃ v₀ ∈ F.Vel, 0 < v₀ := by
    rcases lt_or_gt_of_ne hv₁ne with hlt | hgt
    · exact ⟨-v₁, h.neg_mem v₁ hv₁, by linarith⟩
    · exact ⟨v₁, hv₁, hgt⟩
  -- boosting any frame once more by `v₀`
  have key : ∀ u ∈ F.Vel, 0 < 1 + K * u * v₀ ∧ ∃ w ∈ F.Vel, w * (1 + K * u * v₀) = u + v₀ := by
    intro u hu
    obtain ⟨w, hw, hmat⟩ := h.comp u hu v₀ hv₀
    have hAw := A_comp F K hK hv₀ hmat
    have hprod : 0 < F.A u * F.A v₀ := mul_pos (hpos u hu) (hpos v₀ hv₀)
    have hAwpos := hpos w hw
    rw [hAw] at hAwpos
    have h1 : 0 < 1 + K * u * v₀ := by
      by_contra hle
      replace hle : 1 + K * u * v₀ ≤ 0 := not_lt.mp hle
      nlinarith
    exact ⟨h1, w, hw, velocity_addition F h K hK hu hv₀ hmat⟩
  -- so there are frames as fast as we like
  have grow : ∀ n : ℕ, ∃ u ∈ F.Vel, ((n : ℝ) + 1) * v₀ ≤ u := by
    intro n
    induction n with
    | zero => exact ⟨v₀, hv₀, by simp⟩
    | succ n ih =>
      obtain ⟨u, hu, hle⟩ := ih
      obtain ⟨h1, w, hw, hweq⟩ := key u hu
      refine ⟨w, hw, ?_⟩
      have hupos : 0 < u := lt_of_lt_of_le (by positivity) hle
      have huv : 0 < u * v₀ := mul_pos hupos hv₀pos
      have hlt1 : 1 + K * u * v₀ < 1 := by nlinarith
      have hwpos : 0 < w := by
        by_contra hwle
        replace hwle : w ≤ 0 := not_lt.mp hwle
        nlinarith
      have hww : w * (1 + K * u * v₀) ≤ w := by nlinarith
      push_cast
      linarith
  -- but a fast enough frame, boosted once more, turns the axis around
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (-K * v₀ ^ 2))
  obtain ⟨u, hu, hle⟩ := grow n
  obtain ⟨h1, -⟩ := key u hu
  have hKv : 0 < -K * v₀ ^ 2 := by nlinarith [pow_pos hv₀pos 2]
  rw [div_lt_iff₀ hKv] at hn
  have hKv₀ : 0 < -K * v₀ := by nlinarith
  have h2 : -K * v₀ * (((n : ℝ) + 1) * v₀) ≤ -K * v₀ * u :=
    mul_le_mul_of_nonneg_left hle hKv₀.le
  nlinarith

/-- **Step 6, the case `K = 0`: Galileo.** With `K = 0` the change of frame is
`x' = x - v t`, `t' = t`. Time is the same for everyone and there is no top speed. -/
theorem galilean_of_K_zero (F : Frames) (h : F.Relativity) (hpos : ∀ v ∈ F.Vel, 0 < F.A v)
    (K : ℝ) (hK : ∀ v ∈ F.Vel, F.C v = -K * v * F.A v) (hK0 : K = 0) :
    ∀ v ∈ F.Vel, F.A v = 1 ∧ F.C v = 0 ∧ F.D v = 1 := by
  intro v hv
  have hsq := A_sq F h K hK hv
  have hC : F.C v = 0 := by rw [hK v hv, hK0]; ring
  have hA : F.A v = 1 := by
    have hApos := hpos v hv
    have h2 : (F.A v - 1) * (F.A v + 1) = 0 := by rw [hK0] at hsq; linear_combination hsq
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · linarith
  exact ⟨hA, hC, by rw [D_eq_A F h v hv, hA]⟩

/-- **Step 6, the case `K > 0`: Einstein.** With `K > 0` put `c = 1 / √K`. Then every frame
moves slower than `c`, and the change of frame is the Lorentz transformation
`x' = γ (x - v t)`, `t' = γ (t - v x / c ^ 2)`, `γ = 1 / √(1 - v ^ 2 / c ^ 2)`. -/
theorem lorentz_of_K_pos (F : Frames) (h : F.Relativity) (hpos : ∀ v ∈ F.Vel, 0 < F.A v)
    (K : ℝ) (hKpos : 0 < K) (hK : ∀ v ∈ F.Vel, F.C v = -K * v * F.A v)
    (c : ℝ) (hc : c = 1 / √K) :
    ∀ v ∈ F.Vel, |v| < c ∧ F.A v = 1 / √(1 - v ^ 2 / c ^ 2) ∧
      F.C v = -(v / c ^ 2) * F.A v ∧ F.D v = F.A v := by
  intro v hv
  have hsK : 0 < √K := Real.sqrt_pos.mpr hKpos
  have hcpos : 0 < c := by rw [hc]; positivity
  have hc2 : c ^ 2 = 1 / K := by rw [hc, div_pow, one_pow, Real.sq_sqrt hKpos.le]
  have hKc : K = 1 / c ^ 2 := by rw [hc2, one_div_one_div]
  have hA := hpos v hv
  have hsq := A_sq F h K hK hv
  have hs : 0 < 1 - K * v ^ 2 := by
    by_contra hle
    replace hle : 1 - K * v ^ 2 ≤ 0 := not_lt.mp hle
    nlinarith [sq_pos_of_pos hA]
  have hv2 : v ^ 2 / c ^ 2 = K * v ^ 2 := by rw [hKc]; ring
  refine ⟨?_, ?_, ?_, D_eq_A F h v hv⟩
  · have hlt : v ^ 2 < c ^ 2 := by
      rw [hc2, lt_div_iff₀ hKpos]
      linarith
    exact abs_lt_of_sq_lt_sq hlt hcpos.le
  · rw [hv2]
    have e : 1 - K * v ^ 2 = (1 / F.A v) ^ 2 := by
      rw [div_pow, one_pow, eq_div_iff (pow_ne_zero 2 hA.ne')]
      linear_combination hsq
    rw [e, Real.sqrt_sq (by positivity), one_div_one_div]
  · rw [hK v hv, hKc]
    ring

/-- **Step 6, nothing overtakes the top speed.** Combine two velocities below `c` by
Einstein's rule. The result is again below `c`. -/
theorem velocity_addition_lt (c u v : ℝ) (hc : 0 < c) (hu : |u| < c) (hv : |v| < c) :
    |(u + v) / (1 + u * v / c ^ 2)| < c := by
  rw [abs_lt] at hu hv
  obtain ⟨hu1, hu2⟩ := hu
  obtain ⟨hv1, hv2⟩ := hv
  have hden : 0 < 1 + u * v / c ^ 2 := by
    have h1 : 1 + u * v / c ^ 2 = (c ^ 2 + u * v) / c ^ 2 := by field_simp
    rw [h1]
    apply div_pos _ (by positivity)
    nlinarith [mul_pos (sub_pos.mpr hu2) (sub_pos.mpr hv2),
      mul_pos (sub_pos.mpr hu1) (sub_pos.mpr hv1)]
  rw [abs_lt]
  constructor
  · rw [lt_div_iff₀ hden]
    have h1 : u + v - -c * (1 + u * v / c ^ 2) = (c + u) * (c + v) / c := by
      field_simp
      ring
    have h2 : 0 < (c + u) * (c + v) / c :=
      div_pos (mul_pos (by linarith) (by linarith)) hc
    linarith
  · rw [div_lt_iff₀ hden]
    have h1 : c * (1 + u * v / c ^ 2) - (u + v) = (c - u) * (c - v) / c := by
      field_simp
      ring
    have h2 : 0 < (c - u) * (c - v) / c :=
      div_pos (mul_pos (by linarith) (by linarith)) hc
    linarith

/-- **Step 6, the top speed is the same for everyone, as a formula.** Combine the speed `c`
with any velocity `u` other than `-c` by Einstein's rule. The result is still `c`. At `u = -c`
the rule divides by zero. This is a fact about the formula only. The statements about frames
are `light_ray_invariant` (a signal at speed `c` in one frame moves at speed `c` in every
frame, with no exception) and `light_speed_invariant_of_frames` (every frame velocity `v`
obeys `|v| < c` and combines with `c` to give `c`). -/
theorem light_speed_invariant (c u : ℝ) (hc : c ≠ 0) (hu : u + c ≠ 0) :
    (u + c) / (1 + u * c / c ^ 2) = c := by
  have h1 : 1 + u * c / c ^ 2 = (u + c) / c := by
    field_simp
    ring
  rw [h1]
  field_simp

/-- **Step 6, the interval.** Let `(x', t')` be the image of the event `(x, t)` under a change
of frame of the one-parameter family. Then `t' ^ 2 - K x' ^ 2 = t ^ 2 - K x ^ 2`.
For `K = 1 / c ^ 2` this says all observers agree on `c ^ 2 t ^ 2 - x ^ 2`. -/
theorem interval_invariant (K v γ x t x' t' : ℝ) (hγ : γ ^ 2 * (1 - K * v ^ 2) = 1)
    (h : !![γ, -v * γ; -K * v * γ, γ] *ᵥ ![x, t] = ![x', t']) :
    t' ^ 2 - K * x' ^ 2 = t ^ 2 - K * x ^ 2 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  rw [← h0, ← h1]
  linear_combination (t ^ 2 - K * x ^ 2) * hγ

/-- The interval is the same in every frame of a family that obeys the relativity principle. -/
theorem interval_invariant_of_relativity (F : Frames) (h : F.Relativity) (K : ℝ)
    (hK : ∀ v ∈ F.Vel, F.C v = -K * v * F.A v) {v : ℝ} (hv : v ∈ F.Vel) (x t x' t' : ℝ)
    (hxt : F.mat v *ᵥ ![x, t] = ![x', t']) : t' ^ 2 - K * x' ^ 2 = t ^ 2 - K * x ^ 2 := by
  have hm : F.mat v = !![F.A v, -v * F.A v; -K * v * F.A v, F.A v] := by
    rw [Frames.mat, hK v hv, D_eq_A F h v hv]
  rw [hm] at hxt
  exact interval_invariant K v (F.A v) x t x' t' (A_sq F h K hK hv) hxt

/-- **Step 6, energy and momentum, as algebra.** If energy is `E = γ m c ^ 2` and momentum is
`p = γ m v`, with `γ ^ 2 (1 - v ^ 2 / c ^ 2) = 1`, then `E ^ 2 = (p c) ^ 2 + (m c ^ 2) ^ 2`.
Here `E`, `p` and `γ` are written in by hand and `c` is not tied to a family of frames. The
version that gets `γ` from the change of frame and `c ^ 2 = 1 / K` from the family is
`energy_momentum_of_frames`, with `energy_momentum_lorentz` for the Lorentz branch. -/
theorem energy_momentum (m v c γ : ℝ) (hc : c ≠ 0) (hγ : γ ^ 2 * (1 - v ^ 2 / c ^ 2) = 1) :
    (γ * m * c ^ 2) ^ 2 = (γ * m * v * c) ^ 2 + (m * c ^ 2) ^ 2 := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have h2 : γ ^ 2 * (c ^ 2 - v ^ 2) = c ^ 2 := by
    have h3 : γ ^ 2 * (c ^ 2 - v ^ 2) = γ ^ 2 * (1 - v ^ 2 / c ^ 2) * c ^ 2 := by
      field_simp
    rw [h3, hγ, one_mul]
  linear_combination (m ^ 2 * c ^ 2) * h2

/-! ### The hypotheses can be met -/

/-- Galileo's rule: `x' = x - v t`, `t' = t`, and every velocity is allowed. -/
noncomputable def galilean : Frames where
  Vel := Set.univ
  A := fun _ => 1
  C := fun _ => 0
  D := fun _ => 1

/-- Galileo's rule obeys the relativity principle. So the hypotheses of this file are not
empty, and the case `K = 0` cannot be ruled out by logic alone. -/
theorem galilean_relativity : galilean.Relativity where
  neg_mem := fun _ _ => Set.mem_univ _
  exists_ne := ⟨1, Set.mem_univ _, one_ne_zero⟩
  A_neg := fun _ _ => rfl
  C_neg := fun _ _ => by simp [galilean]
  D_neg := fun _ _ => rfl
  inv := fun v _ => by
    rw [Frames.mat, Frames.mat, Matrix.mul_fin_two, Matrix.one_fin_two]
    exact mat2_ext (by simp [galilean]) (by simp [galilean]) (by simp [galilean])
      (by simp [galilean])
  comp := fun u _ v _ => ⟨u + v, Set.mem_univ _, by
    rw [Frames.mat, Frames.mat, Frames.mat, Matrix.mul_fin_two]
    exact mat2_ext (by simp [galilean]) (by simp [galilean]) (by simp [galilean])
      (by simp [galilean])⟩

/-- Galileo's rule never turns the `x` axis around. -/
theorem galilean_pos : ∀ v ∈ galilean.Vel, 0 < galilean.A v := by
  intro v _
  simp [galilean]

/-- Einstein's stretch factor `1 / √(1 - v ^ 2 / c ^ 2)`. -/
noncomputable def gam (c v : ℝ) : ℝ := 1 / √(1 - v ^ 2 / c ^ 2)

/-- Einstein's rule with top speed `c`. Only velocities strictly between `-c` and `c` are
allowed. The change of frame is `x' = γ (x - v t)`, `t' = γ (t - v x / c ^ 2)`. -/
noncomputable def lorentz (c : ℝ) : Frames where
  Vel := Set.Ioo (-c) c
  A := fun v => gam c v
  C := fun v => -(v / c ^ 2) * gam c v
  D := fun v => gam c v

theorem one_sub_pos {c v : ℝ} (hc : 0 < c) (hv : v ∈ Set.Ioo (-c) c) :
    0 < 1 - v ^ 2 / c ^ 2 := by
  obtain ⟨h1, h2⟩ := hv
  have hlt : v ^ 2 < c ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr h2) (show (0 : ℝ) < v + c by linarith)]
  have h3 : v ^ 2 / c ^ 2 < 1 := (div_lt_one (by positivity)).mpr hlt
  linarith

theorem gam_pos {c v : ℝ} (hc : 0 < c) (hv : v ∈ Set.Ioo (-c) c) : 0 < gam c v :=
  one_div_pos.mpr (Real.sqrt_pos.mpr (one_sub_pos hc hv))

theorem gam_sq {c v : ℝ} (hc : 0 < c) (hv : v ∈ Set.Ioo (-c) c) :
    gam c v ^ 2 * (1 - v ^ 2 / c ^ 2) = 1 := by
  have hs := one_sub_pos hc hv
  unfold gam
  rw [div_pow, one_pow, Real.sq_sqrt hs.le]
  exact one_div_mul_cancel hs.ne'

theorem gam_neg (c v : ℝ) : gam c (-v) = gam c v := by
  unfold gam
  rw [neg_sq]

/-- The denominator in Einstein's rule for adding velocities is positive. -/
theorem denominator_pos {c u v : ℝ} (hc : 0 < c) (hu : u ∈ Set.Ioo (-c) c)
    (hv : v ∈ Set.Ioo (-c) c) : 0 < 1 + u * v / c ^ 2 := by
  obtain ⟨hu1, hu2⟩ := hu
  obtain ⟨hv1, hv2⟩ := hv
  have hc0 : c ≠ 0 := hc.ne'
  have h1 : 1 + u * v / c ^ 2 = (c ^ 2 + u * v) / c ^ 2 := by field_simp
  rw [h1]
  refine div_pos ?_ (by positivity)
  nlinarith [mul_pos (sub_pos.mpr hu2) (sub_pos.mpr hv2),
    mul_pos (sub_pos.mpr hu1) (sub_pos.mpr hv1)]

/-- The matrix of Einstein's change of frame, written out. -/
theorem lorentz_mat (c v : ℝ) :
    (lorentz c).mat v = !![gam c v, -v * gam c v; -(1 / c ^ 2) * v * gam c v, gam c v] := by
  rw [Frames.mat]
  refine mat2_ext rfl rfl ?_ rfl
  show -(v / c ^ 2) * gam c v = -(1 / c ^ 2) * v * gam c v
  ring

/-- The product of two matrices of the one-parameter family, written out. -/
theorem boost_mul (K u v γu γv : ℝ) :
    (!![γu, -u * γu; -K * u * γu, γu] : Matrix (Fin 2) (Fin 2) ℝ) *
        !![γv, -v * γv; -K * v * γv, γv] =
      !![γu * γv * (1 + K * u * v), -(u + v) * (γu * γv);
         -K * (u + v) * (γu * γv), γu * γv * (1 + K * u * v)] := by
  rw [Matrix.mul_fin_two]
  exact mat2_ext (by ring) (by ring) (by ring) (by ring)

/-- The stretch factor of two Einstein boosts in a row. -/
theorem gam_comp {c u v : ℝ} (hc : 0 < c) (hu : u ∈ Set.Ioo (-c) c) (hv : v ∈ Set.Ioo (-c) c) :
    gam c ((u + v) / (1 + u * v / c ^ 2)) = gam c u * gam c v * (1 + u * v / c ^ 2) := by
  have hp : 0 < 1 + u * v / c ^ 2 := denominator_pos hc hu hv
  have hw : (u + v) / (1 + u * v / c ^ 2) ∈ Set.Ioo (-c) c :=
    abs_lt.mp (velocity_addition_lt c u v hc (abs_lt.mpr hu) (abs_lt.mpr hv))
  have hgu := gam_sq hc hu
  have hgv := gam_sq hc hv
  have hgw := gam_sq hc hw
  have hsw_pos := one_sub_pos hc hw
  have hpos1 : 0 < gam c ((u + v) / (1 + u * v / c ^ 2)) := gam_pos hc hw
  have hpos2 : 0 < gam c u * gam c v * (1 + u * v / c ^ 2) :=
    mul_pos (mul_pos (gam_pos hc hu) (gam_pos hc hv)) hp
  generalize hpdef : 1 + u * v / c ^ 2 = p at *
  have hwp : (u + v) / p * p = u + v := div_mul_cancel₀ _ hp.ne'
  have hsw : (1 - ((u + v) / p) ^ 2 / c ^ 2) * p ^ 2 =
      (1 - u ^ 2 / c ^ 2) * (1 - v ^ 2 / c ^ 2) := by
    have h1 : (1 - ((u + v) / p) ^ 2 / c ^ 2) * p ^ 2 =
        p ^ 2 - ((u + v) / p * p) ^ 2 / c ^ 2 := by ring
    rw [h1, hwp, ← hpdef]
    ring
  have hsq : (gam c u * gam c v * p) ^ 2 * (1 - ((u + v) / p) ^ 2 / c ^ 2) = 1 := by
    calc (gam c u * gam c v * p) ^ 2 * (1 - ((u + v) / p) ^ 2 / c ^ 2)
        = gam c u ^ 2 * gam c v ^ 2 * ((1 - ((u + v) / p) ^ 2 / c ^ 2) * p ^ 2) := by ring
      _ = (gam c u ^ 2 * (1 - u ^ 2 / c ^ 2)) * (gam c v ^ 2 * (1 - v ^ 2 / c ^ 2)) := by
          rw [hsw]; ring
      _ = 1 := by rw [hgu, hgv, one_mul]
  have heq : gam c ((u + v) / p) ^ 2 = (gam c u * gam c v * p) ^ 2 := by
    have h0 : (gam c ((u + v) / p) ^ 2 - (gam c u * gam c v * p) ^ 2) *
        (1 - ((u + v) / p) ^ 2 / c ^ 2) = 0 := by
      linear_combination hgw - hsq
    rcases mul_eq_zero.mp h0 with h | h
    · linarith
    · exact absurd h hsw_pos.ne'
  exact (sq_eq_sq₀ hpos1.le hpos2.le).mp heq

/-- **Einstein's rule obeys the relativity principle.** So the hypotheses of this file are
met by the case `K = 1 / c ^ 2` as well. Logic leaves two cases, Galileo and Einstein.
Experiment picks Einstein. -/
theorem lorentz_relativity (c : ℝ) (hc : 0 < c) : (lorentz c).Relativity where
  neg_mem := fun v hv => ⟨by linarith [hv.2], by linarith [hv.1]⟩
  exists_ne := ⟨c / 2, ⟨by linarith, by linarith⟩, by positivity⟩
  A_neg := fun v _ => gam_neg c v
  C_neg := fun v _ => by
    show -(-v / c ^ 2) * gam c (-v) = -(-(v / c ^ 2) * gam c v)
    rw [gam_neg]
    ring
  D_neg := fun v _ => gam_neg c v
  inv := fun v hv => by
    have hs := gam_sq hc hv
    rw [lorentz_mat, lorentz_mat, gam_neg, boost_mul, Matrix.one_fin_two]
    refine mat2_ext ?_ ?_ ?_ ?_
    · linear_combination hs
    · ring
    · ring
    · linear_combination hs
  comp := fun u hu v hv => by
    have hp : 0 < 1 + u * v / c ^ 2 := denominator_pos hc hu hv
    have hw : (u + v) / (1 + u * v / c ^ 2) ∈ Set.Ioo (-c) c :=
      abs_lt.mp (velocity_addition_lt c u v hc (abs_lt.mpr hu) (abs_lt.mpr hv))
    refine ⟨(u + v) / (1 + u * v / c ^ 2), hw, ?_⟩
    have hgw := gam_comp hc hu hv
    have hwp : (u + v) / (1 + u * v / c ^ 2) * (1 + u * v / c ^ 2) = u + v :=
      div_mul_cancel₀ _ hp.ne'
    rw [lorentz_mat, lorentz_mat, lorentz_mat, boost_mul, hgw]
    refine mat2_ext ?_ ?_ ?_ ?_
    · ring
    · linear_combination (gam c u * gam c v) * hwp
    · linear_combination (1 / c ^ 2 * (gam c u * gam c v)) * hwp
    · ring

/-- Einstein's rule never turns the `x` axis around. -/
theorem lorentz_pos (c : ℝ) (hc : 0 < c) : ∀ v ∈ (lorentz c).Vel, 0 < (lorentz c).A v :=
  fun _ hv => gam_pos hc hv

/-- For Einstein's rule the constant of `one_parameter_family` is `K = 1 / c ^ 2`. -/
theorem lorentz_K (c : ℝ) :
    ∀ v ∈ (lorentz c).Vel, (lorentz c).C v = -(1 / c ^ 2) * v * (lorentz c).A v := by
  intro v _
  show -(v / c ^ 2) * gam c v = -(1 / c ^ 2) * v * gam c v
  ring

/-! ### Light rays and energy-momentum, seen through a change of frame -/

/-- **Step 6, light moves at `c` in every frame.** Let the family have constant `K` with
`K c ^ 2 = 1`. Take a signal that moves at speed `c` to the right (`s = 1`) or to the left
(`s = -1`) in one frame: it passes the event `(s c t, t)`. The change of frame with any
velocity `v` of the family sends this event to an event `(x', t')` with `x' = s c t'`. So the
signal moves at the same speed `c` in the new frame. -/
theorem light_ray_invariant (F : Frames) (h : F.Relativity) (K : ℝ)
    (hK : ∀ v ∈ F.Vel, F.C v = -K * v * F.A v) (c : ℝ) (hc : K * c ^ 2 = 1) (s : ℝ)
    (hs : s ^ 2 = 1) {v : ℝ} (hv : v ∈ F.Vel) (t x' t' : ℝ)
    (hxt : F.mat v *ᵥ ![s * c * t, t] = ![x', t']) : x' = s * c * t' := by
  have h0 := congrFun hxt 0
  have h1 := congrFun hxt 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Frames.mat] at h0 h1
  rw [hK v hv, D_eq_A F h v hv] at h1
  linear_combination -h0 + s * c * h1 + (v * F.A v * t) * hc + (K * v * F.A v * c ^ 2 * t) * hs

/-- **Step 6, the top speed combined with any frame velocity is the top speed.** In a family
that obeys the relativity principle, never turns the `x` axis around, and has constant
`K = 1 / c ^ 2` with `c > 0`, every frame velocity `v` has `|v| < c`, and Einstein's rule
combines `v` with `c` to give `c`. Here the exception `v = -c` of `light_speed_invariant`
cannot occur. -/
theorem light_speed_invariant_of_frames (F : Frames) (h : F.Relativity)
    (hpos : ∀ v ∈ F.Vel, 0 < F.A v) (K : ℝ) (hK : ∀ v ∈ F.Vel, F.C v = -K * v * F.A v)
    (c : ℝ) (hc0 : 0 < c) (hc : K * c ^ 2 = 1) {v : ℝ} (hv : v ∈ F.Vel) :
    |v| < c ∧ (v + c) / (1 + v * c / c ^ 2) = c := by
  have hKc : K = (1 / c) ^ 2 := by
    field_simp
    linear_combination hc
  have hKpos : 0 < K := by rw [hKc]; positivity
  have hcK : c = 1 / √K := by
    rw [hKc, Real.sqrt_sq (by positivity), one_div_one_div]
  have hlt := (lorentz_of_K_pos F h hpos K hKpos hK c hcK v hv).1
  refine ⟨hlt, light_speed_invariant c v hc0.ne' ?_⟩
  have := neg_abs_le v
  linarith

/-- The energy and momentum of a body of mass `m`, as the column `(p, E / c ^ 2)`, seen from
the frame with velocity `v` when the body is at rest in the original frame. It is the image
under the change of frame of the column `(0, m)`, which is `m` times the body's displacement
`(0, 1)` per unit of its own time. This is the standard definition of the energy-momentum
vector as mass times the rate of change of position and of time per unit of the body's own
time. The factor `γ` is not written in: it comes out of the change of frame
(`fourMomentum_eq`). -/
def Frames.fourMomentum (F : Frames) (m v : ℝ) : Fin 2 → ℝ := F.mat v *ᵥ ![0, m]

/-- Seen from the frame with velocity `v`, the body moves at velocity `-v`. Its momentum is
`γ m (-v)` and its energy over `c ^ 2` is `γ m`, with `γ = F.A v` the stretch factor of the
change of frame. -/
theorem fourMomentum_eq (F : Frames) (h : F.Relativity) (m : ℝ) {v : ℝ} (hv : v ∈ F.Vel) :
    F.fourMomentum m v = ![F.A v * m * (-v), F.A v * m] := by
  ext i
  fin_cases i
  · simp [Frames.fourMomentum, Frames.mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · simp [Frames.fourMomentum, Frames.mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      D_eq_A F h v hv]

/-- **The mass shell.** For any constant `K` of the family, the energy-momentum column
`(p, ε)` with `ε = E / c ^ 2` obeys `ε ^ 2 - K p ^ 2 = m ^ 2` in every frame. This is the
invariance of the interval applied to `(0, m)`. -/
theorem fourMomentum_mass_shell (F : Frames) (h : F.Relativity) (K : ℝ)
    (hK : ∀ v ∈ F.Vel, F.C v = -K * v * F.A v) (m : ℝ) {v : ℝ} (hv : v ∈ F.Vel) :
    F.fourMomentum m v 1 ^ 2 - K * F.fourMomentum m v 0 ^ 2 = m ^ 2 := by
  have hxt : F.mat v *ᵥ ![0, m] = ![F.fourMomentum m v 0, F.fourMomentum m v 1] := by
    ext i
    fin_cases i <;> rfl
  have := interval_invariant_of_relativity F h K hK hv 0 m _ _ hxt
  simpa using this

/-- **Step 6, energy and momentum from the change of frame.** Let the family have constant
`K` with `K c ^ 2 = 1`. Take momentum `p = (F.fourMomentum m v) 0` and energy
`E = c ^ 2 (F.fourMomentum m v) 1`. Then `E ^ 2 = (p c) ^ 2 + (m c ^ 2) ^ 2` in every frame of
the family. Nothing but the definition of `fourMomentum` is put in by hand. -/
theorem energy_momentum_of_frames (F : Frames) (h : F.Relativity) (K : ℝ)
    (hK : ∀ v ∈ F.Vel, F.C v = -K * v * F.A v) (c : ℝ) (hc : K * c ^ 2 = 1) (m : ℝ) {v : ℝ}
    (hv : v ∈ F.Vel) :
    (c ^ 2 * F.fourMomentum m v 1) ^ 2 =
      (F.fourMomentum m v 0 * c) ^ 2 + (m * c ^ 2) ^ 2 := by
  have hs := fourMomentum_mass_shell F h K hK m hv
  linear_combination c ^ 4 * hs + (F.fourMomentum m v 0 ^ 2 * c ^ 2) * hc

/-- **Step 6, `E = γ m c ^ 2` and `p = γ m u` on the Lorentz branch.** Let the family obey the
relativity principle, never turn the `x` axis around, and have constant `K = 1 / c ^ 2` with
`c > 0`. A body of mass `m` at rest in one frame moves, seen from the frame with velocity
`v`, at velocity `u = -v` with `|u| < c`. Its momentum is `γ m u` and its energy is
`γ m c ^ 2`, with `γ = 1 / √(1 - u ^ 2 / c ^ 2)`, and `E ^ 2 = (p c) ^ 2 + (m c ^ 2) ^ 2`.
So `energy_momentum` holds with `E` and `p` derived and `γ` and `c` tied to the family. -/
theorem energy_momentum_lorentz (F : Frames) (h : F.Relativity)
    (hpos : ∀ v ∈ F.Vel, 0 < F.A v) (K : ℝ) (hK : ∀ v ∈ F.Vel, F.C v = -K * v * F.A v)
    (c : ℝ) (hc0 : 0 < c) (hc : K * c ^ 2 = 1) (m : ℝ) {v : ℝ} (hv : v ∈ F.Vel) :
    |(-v)| < c ∧ F.fourMomentum m v 0 = gam c (-v) * m * (-v) ∧
      c ^ 2 * F.fourMomentum m v 1 = gam c (-v) * m * c ^ 2 ∧
      (c ^ 2 * F.fourMomentum m v 1) ^ 2 =
        (F.fourMomentum m v 0 * c) ^ 2 + (m * c ^ 2) ^ 2 := by
  have hKc : K = (1 / c) ^ 2 := by
    field_simp
    linear_combination hc
  have hKpos : 0 < K := by rw [hKc]; positivity
  have hcK : c = 1 / √K := by
    rw [hKc, Real.sqrt_sq (by positivity), one_div_one_div]
  obtain ⟨hlt, hA, -, -⟩ := lorentz_of_K_pos F h hpos K hKpos hK c hcK v hv
  have hg : F.A v = gam c (-v) := by rw [gam_neg, hA, gam]
  have hp := fourMomentum_eq F h m hv
  refine ⟨by rwa [abs_neg], ?_, ?_, energy_momentum_of_frames F h K hK c hc m hv⟩
  · rw [hp, hg]
    simp
  · rw [hp, hg]
    simp
    ring

/-- The hypotheses of `energy_momentum_lorentz` and `light_speed_invariant_of_frames` can be
met: in Einstein's family with top speed `c`, a body of mass `m` at rest in one frame has,
seen from the frame with velocity `v`, momentum `γ m (-v)` and energy `γ m c ^ 2` with
`E ^ 2 = (p c) ^ 2 + (m c ^ 2) ^ 2`, and `v` combined with `c` is `c`. -/
theorem lorentz_energy_momentum (c : ℝ) (hc : 0 < c) (m : ℝ) {v : ℝ}
    (hv : v ∈ (lorentz c).Vel) :
    (lorentz c).fourMomentum m v 0 = gam c (-v) * m * (-v) ∧
      c ^ 2 * (lorentz c).fourMomentum m v 1 = gam c (-v) * m * c ^ 2 ∧
      (c ^ 2 * (lorentz c).fourMomentum m v 1) ^ 2 =
        ((lorentz c).fourMomentum m v 0 * c) ^ 2 + (m * c ^ 2) ^ 2 ∧
      (v + c) / (1 + v * c / c ^ 2) = c := by
  have hKc : 1 / c ^ 2 * c ^ 2 = 1 := by field_simp
  obtain ⟨-, h1, h2, h3⟩ := energy_momentum_lorentz (lorentz c) (lorentz_relativity c hc)
    (lorentz_pos c hc) (1 / c ^ 2) (lorentz_K c) c hc hKc m hv
  exact ⟨h1, h2, h3, (light_speed_invariant_of_frames (lorentz c) (lorentz_relativity c hc)
    (lorentz_pos c hc) (1 / c ^ 2) (lorentz_K c) c hc hKc hv).2⟩

/-! ### Step 6 in one statement -/

/-- The constant `K` of a family is unique. -/
theorem K_unique (F : Frames) (h : F.Relativity) (K K' : ℝ)
    (hK : ∀ v ∈ F.Vel, F.C v = -K * v * F.A v) (hK' : ∀ v ∈ F.Vel, F.C v = -K' * v * F.A v) :
    K = K' := by
  obtain ⟨v₀, hv₀, hv₀ne⟩ := h.exists_ne
  have hA := A_ne_zero F h v₀ hv₀
  have h1 := hK v₀ hv₀
  have h2 := hK' v₀ hv₀
  have h3 : (K - K') * (v₀ * F.A v₀) = 0 := by linear_combination h1 - h2
  rcases mul_eq_zero.mp h3 with h4 | h4
  · linarith
  · exact absurd h4 (mul_ne_zero hv₀ne hA)

/-- **Step 6 in one statement: Galileo or Einstein.** Take any family of linear changes of
frame that obeys the relativity principle and never turns the `x` axis around. Then one of
two things holds. Either it is Galileo's rule, with the same time for everyone. Or there is a
top speed `c`, every frame moves slower than `c`, and the rule is Einstein's. -/
theorem galileo_or_einstein (F : Frames) (h : F.Relativity) (hpos : ∀ v ∈ F.Vel, 0 < F.A v) :
    (∀ v ∈ F.Vel, F.A v = 1 ∧ F.C v = 0 ∧ F.D v = 1) ∨
      ∃ c : ℝ, 0 < c ∧ ∀ v ∈ F.Vel, |v| < c ∧ F.A v = 1 / √(1 - v ^ 2 / c ^ 2) ∧
        F.C v = -(v / c ^ 2) * F.A v ∧ F.D v = F.A v := by
  obtain ⟨K, hKall⟩ := one_parameter_family F h
  have hK : ∀ v ∈ F.Vel, F.C v = -K * v * F.A v := fun v hv => (hKall v hv).2.1
  have hK0 := K_nonneg F h hpos K hK
  rcases hK0.eq_or_lt with h0 | hlt
  · exact Or.inl (galilean_of_K_zero F h hpos K hK h0.symm)
  · exact Or.inr ⟨1 / √K, one_div_pos.mpr (Real.sqrt_pos.mpr hlt),
      lorentz_of_K_pos F h hpos K hlt hK (1 / √K) rfl⟩

end Theory.Relativity
