import math.AdSRegularSlices

/-!
# The initial metric of the lowest mode in the regular Einstein–scalar system

Let `F` solve the regular system of `AdSRegularSystem` on a box `|t| < τ`, `|y| < r` with `τ > 0`
and `r > 1`, and let the data at time zero be the lowest linear mode: `Ψ(0, y) = c` and
`X(0, y) = 0` for `0 ≤ y ≤ 1`. Then the constraint equation alone fixes the size of the metric
function `A` at time zero:

* `lt_one_of_data`: if `c ≠ 0`, then `A(0, y) < 1` for `0 < y < 1`;
* `le_one_of_data`: `A(0, y) ≤ 1` for `0 ≤ y ≤ 1`;
* `one_sub_le_of_data`: `1 - 4 c² ≤ A(0, y)` for `0 ≤ y ≤ 1`.

The proof uses the weighted mass `G(y) = y (1 - A(0, y)) / (1 - y)²`. The energy density of the
data is `16 c² y (1 - y)³`, and the constraint equation gives `G'(y) = 8 c² y² (1 - y) A(0, y)` on
`0 < y < 1`. Since `A > 0` and `G(0) = 0`, the function `G` is increasing, which gives `A ≤ 1`.
Then `G' ≤ 8 c² y`, so `G(y) ≤ 4 c² y²` and `1 - A(0, y) ≤ 4 c² y (1 - y)² ≤ 4 c²`.

Only the equations at time zero are used. Nothing is said about later times, and the existence of
a solution is not proved here.
-/
namespace Theory.AdSRegular
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open Fields (box)

/-! ## Two comparison lemmas on an interval `[0, y]` -/

/-- A function that vanishes at `0`, is continuous on `[0, y]` and has a nonnegative derivative
on `(0, y)` is nonnegative at `y`. -/
theorem nonneg_of_hasDerivAt_nonneg {φ φ' : ℝ → ℝ} {y : ℝ} (hy : 0 ≤ y) (h0 : φ 0 = 0)
    (hc : ∀ v ∈ Icc (0 : ℝ) y, ContinuousAt φ v)
    (hd : ∀ v ∈ Ioo (0 : ℝ) y, HasDerivAt φ (φ' v) v)
    (hp : ∀ v ∈ Ioo (0 : ℝ) y, 0 ≤ φ' v) : 0 ≤ φ y := by
  have hm : MonotoneOn φ (Icc 0 y) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := φ') (convex_Icc 0 y)
      (fun v hv => (hc v hv).continuousWithinAt) ?_ ?_
    · intro v hv
      rw [interior_Icc] at hv ⊢
      exact (hd v hv).hasDerivWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      exact hp v hv
  have hle := hm (left_mem_Icc.2 hy) (right_mem_Icc.2 hy) hy
  rwa [h0] at hle

/-- A function that vanishes at `0`, is continuous on `[0, y]` and has a positive derivative on
`(0, y)` is positive at `y > 0`. -/
theorem pos_of_hasDerivAt_pos {φ φ' : ℝ → ℝ} {y : ℝ} (hy : 0 < y) (h0 : φ 0 = 0)
    (hc : ∀ v ∈ Icc (0 : ℝ) y, ContinuousAt φ v)
    (hd : ∀ v ∈ Ioo (0 : ℝ) y, HasDerivAt φ (φ' v) v)
    (hp : ∀ v ∈ Ioo (0 : ℝ) y, 0 < φ' v) : 0 < φ y := by
  have hm : StrictMonoOn φ (Icc 0 y) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := φ') (convex_Icc 0 y)
      (fun v hv => (hc v hv).continuousWithinAt) ?_ ?_
    · intro v hv
      rw [interior_Icc] at hv ⊢
      exact (hd v hv).hasDerivWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      exact hp v hv
  have hlt := hm (left_mem_Icc.2 hy.le) (right_mem_Icc.2 hy.le) hy
  rwa [h0] at hlt

variable {F : Fields} {τ r c y : ℝ}

/-! ## The energy of the data -/

/-- For a constant initial scalar the `y` derivative of `Ψ` vanishes at time zero. -/
theorem dy_Ψ_initial (hΨ : ∀ y ∈ Icc (0 : ℝ) 1, F.Ψ (0, y) = c) (hy : y ∈ Ioo (0 : ℝ) 1) :
    dy F.Ψ 0 y = 0 := by
  have he : (fun v => F.Ψ (0, v)) =ᶠ[𝓝 y] fun _ => c := by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with v hv
    exact hΨ v ⟨hv.1.le, hv.2.le⟩
  exact he.deriv_eq.trans (deriv_const y c)

/-- The energy density of the data `Ψ = c`, `X = 0` is `16 c² y (1 - y)³`. -/
theorem energy_initial (hΨ : ∀ y ∈ Icc (0 : ℝ) 1, F.Ψ (0, y) = c)
    (hX : ∀ y ∈ Icc (0 : ℝ) 1, F.X (0, y) = 0) (hy : y ∈ Ioo (0 : ℝ) 1) :
    F.energy (0, y) = 16 * c ^ 2 * y * (1 - y) ^ 3 := by
  have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
  rw [Fields.energy_apply, Fields.g_apply, dy_Ψ_initial hΨ hy, hΨ y hy', hX y hy']
  ring

/-! ## The weighted mass -/

/-- The weighted mass `y (1 - A) / (1 - y)²` at time zero. -/
def weight (F : Fields) (y : ℝ) : ℝ := y * (1 - F.A (0, y)) / (1 - y) ^ 2

/-- The weighted mass vanishes at the centre. -/
theorem weight_zero (F : Fields) : weight F 0 = 0 := by
  show 0 * (1 - F.A (0, 0)) / (1 - 0) ^ 2 = 0
  rw [zero_mul, zero_div]

/-- The weighted mass times `(1 - y)²` is `y (1 - A)`. -/
theorem weight_mul (F : Fields) (hy : y < 1) :
    weight F y * (1 - y) ^ 2 = y * (1 - F.A (0, y)) :=
  div_mul_cancel₀ _ (pow_pos (sub_pos.2 hy) 2).ne'

/-- The derivative of the weighted mass, from calculus alone. -/
theorem hasDerivAt_weight_aux (hA : ContDiffOn ℝ (⊤ : ℕ∞) F.A (box τ r)) (hτ : 0 < τ)
    (hy : y ∈ Ioo (-r) r) (hy1 : y ≠ 1) :
    HasDerivAt (weight F)
      ((1 - y) * ((1 + y) * (1 - F.A (0, y)) - y * (1 - y) * dy F.A 0 y) / ((1 - y) ^ 2) ^ 2)
      y := by
  have hAd : HasDerivAt (fun v => F.A (0, v)) (dy F.A 0 y) y :=
    hasDerivAt_dy hA ⟨by linarith, hτ⟩ hy
  have hnum : HasDerivAt (fun v => v * (1 - F.A (0, v)))
      (1 * (1 - F.A (0, y)) + y * -dy F.A 0 y) y := (hasDerivAt_id' y).mul (hAd.const_sub 1)
  have hden : HasDerivAt (fun v : ℝ => (1 - v) ^ 2) (2 * (1 - y) * -1) y :=
    hasDerivAt_pow_two ((hasDerivAt_id' y).const_sub 1)
  have hne : (1 - y) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 (Ne.symm hy1))
  have hdiv : HasDerivAt (fun v => v * (1 - F.A (0, v)) / (1 - v) ^ 2)
      (((1 * (1 - F.A (0, y)) + y * -dy F.A 0 y) * (1 - y) ^ 2 -
        y * (1 - F.A (0, y)) * (2 * (1 - y) * -1)) / ((1 - y) ^ 2) ^ 2) y :=
    hnum.div hden hne
  exact hdiv.congr_deriv (by ring)

/-- The weighted mass is continuous on `[0, 1)`. -/
theorem continuousAt_weight (h : F.Solves τ r) (hτ : 0 < τ) (hr : 1 < r)
    (hy : y ∈ Ico (0 : ℝ) 1) : ContinuousAt (weight F) y :=
  (hasDerivAt_weight_aux h.smooth_A hτ ⟨by linarith [hy.1], by linarith [hy.2]⟩
    hy.2.ne).continuousAt

/-- With the constraint equation and the data `Ψ = c`, `X = 0`, the weighted mass has the
derivative `8 c² y² (1 - y) A` on `0 < y < 1`. -/
theorem hasDerivAt_weight (h : F.Solves τ r) (hτ : 0 < τ) (hr : 1 < r)
    (hΨ : ∀ y ∈ Icc (0 : ℝ) 1, F.Ψ (0, y) = c) (hX : ∀ y ∈ Icc (0 : ℝ) 1, F.X (0, y) = 0)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (weight F) (8 * c ^ 2 * y ^ 2 * (1 - y) * F.A (0, y)) y := by
  have h0 : (0 : ℝ) ∈ Ioo (-τ) τ := ⟨by linarith, hτ⟩
  have e3 := (h.evolve 0 h0 y hy).2.2.1
  rw [energy_initial hΨ hX hy] at e3
  have hne : ((1 - y) ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero 2 (sub_pos.2 hy.2).ne')
  refine (hasDerivAt_weight_aux h.smooth_A hτ ⟨by linarith [hy.1], by linarith [hy.2]⟩
    hy.2.ne).congr_deriv ?_
  rw [div_eq_iff hne]
  linear_combination (-(1 - y)) * e3

/-! ## The size of `A` at time zero -/

/-- `A(0, y) < 1` follows from a positive weighted mass. -/
theorem lt_one_of_weight_pos (hy : y ∈ Ioo (0 : ℝ) 1) (hw : 0 < weight F y) :
    F.A (0, y) < 1 := by
  have h2 : 0 < y * (1 - F.A (0, y)) := by
    rw [← weight_mul F hy.2]
    exact mul_pos hw (pow_pos (sub_pos.2 hy.2) 2)
  by_contra hcon
  have h3 : 0 ≤ y * (F.A (0, y) - 1) := mul_nonneg hy.1.le (sub_nonneg.2 (not_lt.1 hcon))
  linarith

/-- **The data are not the vacuum.** If `c ≠ 0`, then `A(0, y) < 1` for `0 < y < 1`. -/
theorem lt_one_of_data (F : Fields) {τ r c : ℝ} (hτ : 0 < τ) (hr : 1 < r) (h : F.Solves τ r)
    (hΨ : ∀ y ∈ Icc (0 : ℝ) 1, F.Ψ (0, y) = c) (hX : ∀ y ∈ Icc (0 : ℝ) 1, F.X (0, y) = 0)
    (hc : c ≠ 0) : ∀ y ∈ Ioo (0 : ℝ) 1, F.A (0, y) < 1 := by
  intro y hy
  have h0 : (0 : ℝ) ∈ Ioo (-τ) τ := ⟨by linarith, hτ⟩
  refine lt_one_of_weight_pos hy (pos_of_hasDerivAt_pos (φ := weight F)
    (φ' := fun v => 8 * c ^ 2 * v ^ 2 * (1 - v) * F.A (0, v)) hy.1 (weight_zero F)
    (fun v hv => continuousAt_weight h hτ hr ⟨hv.1, lt_of_le_of_lt hv.2 hy.2⟩)
    (fun v hv => hasDerivAt_weight h hτ hr hΨ hX ⟨hv.1, hv.2.trans hy.2⟩) ?_)
  intro v hv
  have hA : 0 < F.A (0, v) := h.positive 0 h0 v ⟨hv.1.le, (hv.2.trans hy.2).le⟩
  have hc2 : 0 < c ^ 2 := lt_of_le_of_ne (sq_nonneg c) (pow_ne_zero 2 hc).symm
  have h1 : 0 < 1 - v := sub_pos.2 (hv.2.trans hy.2)
  show 0 < 8 * c ^ 2 * v ^ 2 * (1 - v) * F.A (0, v)
  exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hc2) (pow_pos hv.1 2)) h1) hA

/-- The weighted mass is nonnegative on `0 < y < 1`. -/
theorem weight_nonneg (h : F.Solves τ r) (hτ : 0 < τ) (hr : 1 < r)
    (hΨ : ∀ y ∈ Icc (0 : ℝ) 1, F.Ψ (0, y) = c) (hX : ∀ y ∈ Icc (0 : ℝ) 1, F.X (0, y) = 0)
    (hy : y ∈ Ioo (0 : ℝ) 1) : 0 ≤ weight F y := by
  have h0 : (0 : ℝ) ∈ Ioo (-τ) τ := ⟨by linarith, hτ⟩
  refine nonneg_of_hasDerivAt_nonneg (φ := weight F)
    (φ' := fun v => 8 * c ^ 2 * v ^ 2 * (1 - v) * F.A (0, v)) hy.1.le (weight_zero F)
    (fun v hv => continuousAt_weight h hτ hr ⟨hv.1, lt_of_le_of_lt hv.2 hy.2⟩)
    (fun v hv => hasDerivAt_weight h hτ hr hΨ hX ⟨hv.1, hv.2.trans hy.2⟩) ?_
  intro v hv
  have hA : 0 < F.A (0, v) := h.positive 0 h0 v ⟨hv.1.le, (hv.2.trans hy.2).le⟩
  have h1 : 0 < 1 - v := sub_pos.2 (hv.2.trans hy.2)
  show 0 ≤ 8 * c ^ 2 * v ^ 2 * (1 - v) * F.A (0, v)
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg c))
    (sq_nonneg v)) h1.le) hA.le

/-- `A(0, y) ≤ 1` for `0 ≤ y ≤ 1`, for any constant `c`. -/
theorem le_one_of_data (F : Fields) {τ r c : ℝ} (hτ : 0 < τ) (hr : 1 < r) (h : F.Solves τ r)
    (hΨ : ∀ y ∈ Icc (0 : ℝ) 1, F.Ψ (0, y) = c) (hX : ∀ y ∈ Icc (0 : ℝ) 1, F.X (0, y) = 0) :
    ∀ y ∈ Icc (0 : ℝ) 1, F.A (0, y) ≤ 1 := by
  intro y hy
  have h0 : (0 : ℝ) ∈ Ioo (-τ) τ := ⟨by linarith, hτ⟩
  rcases eq_or_lt_of_le hy.1 with hy0 | hpos
  · rw [← hy0]
    exact (h.centre 0 h0).2.1.le
  rcases eq_or_lt_of_le hy.2 with hy1 | hlt
  · rw [hy1]
    exact (h.centre 0 h0).2.2.le
  have hw : 0 ≤ weight F y := weight_nonneg h hτ hr hΨ hX ⟨hpos, hlt⟩
  have h2 : 0 ≤ y * (1 - F.A (0, y)) := by
    rw [← weight_mul F hlt]
    exact mul_nonneg hw (sq_nonneg _)
  by_contra hcon
  have h3 : 0 < y * (F.A (0, y) - 1) := mul_pos hpos (sub_pos.2 (not_le.1 hcon))
  linarith

/-- The weighted mass is at most `4 c² y²` on `0 < y < 1`. -/
theorem weight_le (h : F.Solves τ r) (hτ : 0 < τ) (hr : 1 < r)
    (hΨ : ∀ y ∈ Icc (0 : ℝ) 1, F.Ψ (0, y) = c) (hX : ∀ y ∈ Icc (0 : ℝ) 1, F.X (0, y) = 0)
    (hy : y ∈ Ioo (0 : ℝ) 1) : weight F y ≤ 4 * c ^ 2 * y ^ 2 := by
  have hpoly : Continuous fun v : ℝ => 4 * c ^ 2 * v ^ 2 := by fun_prop
  have hz : (fun v => 4 * c ^ 2 * v ^ 2 - weight F v) 0 = 0 := by
    show 4 * c ^ 2 * 0 ^ 2 - weight F 0 = 0
    rw [weight_zero]
    ring
  have key : 0 ≤ (fun v => 4 * c ^ 2 * v ^ 2 - weight F v) y := by
    refine nonneg_of_hasDerivAt_nonneg (φ := fun v => 4 * c ^ 2 * v ^ 2 - weight F v)
      (φ' := fun v => 4 * c ^ 2 * (2 * v * 1) - 8 * c ^ 2 * v ^ 2 * (1 - v) * F.A (0, v))
      hy.1.le hz
      (fun v hv => hpoly.continuousAt.sub
        (continuousAt_weight h hτ hr ⟨hv.1, lt_of_le_of_lt hv.2 hy.2⟩))
      (fun v hv => ((hasDerivAt_pow_two (hasDerivAt_id' v)).const_mul (4 * c ^ 2)).sub
        (hasDerivAt_weight h hτ hr hΨ hX ⟨hv.1, hv.2.trans hy.2⟩)) ?_
    intro v hv
    have hv1 : v < 1 := hv.2.trans hy.2
    have hA1 : 0 ≤ 1 - F.A (0, v) :=
      sub_nonneg.2 (le_one_of_data F hτ hr h hΨ hX v ⟨hv.1.le, hv1.le⟩)
    have h1 : 0 ≤ 1 - v := (sub_pos.2 hv1).le
    have hid : 4 * c ^ 2 * (2 * v * 1) - 8 * c ^ 2 * v ^ 2 * (1 - v) * F.A (0, v) =
        8 * c ^ 2 * v * ((1 - F.A (0, v)) * (v * (1 - v)) + (1 - v) + v ^ 2) := by ring
    show 0 ≤ 4 * c ^ 2 * (2 * v * 1) - 8 * c ^ 2 * v ^ 2 * (1 - v) * F.A (0, v)
    rw [hid]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg c)) hv.1.le)
      (add_nonneg (add_nonneg (mul_nonneg hA1 (mul_nonneg hv.1.le h1)) h1) (sq_nonneg v))
  have key' : 0 ≤ 4 * c ^ 2 * y ^ 2 - weight F y := key
  linarith

/-- **The data are close to the vacuum.** `1 - 4 c² ≤ A(0, y)` for `0 ≤ y ≤ 1`. -/
theorem one_sub_le_of_data (F : Fields) {τ r c : ℝ} (hτ : 0 < τ) (hr : 1 < r)
    (h : F.Solves τ r) (hΨ : ∀ y ∈ Icc (0 : ℝ) 1, F.Ψ (0, y) = c)
    (hX : ∀ y ∈ Icc (0 : ℝ) 1, F.X (0, y) = 0) :
    ∀ y ∈ Icc (0 : ℝ) 1, 1 - 4 * c ^ 2 ≤ F.A (0, y) := by
  intro y hy
  have h0 : (0 : ℝ) ∈ Ioo (-τ) τ := ⟨by linarith, hτ⟩
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
  rcases eq_or_lt_of_le hy.1 with hy0 | hpos
  · rw [← hy0, (h.centre 0 h0).2.1]
    linarith
  rcases eq_or_lt_of_le hy.2 with hy1 | hlt
  · rw [hy1, (h.centre 0 h0).2.2]
    linarith
  have hw : weight F y ≤ 4 * c ^ 2 * y ^ 2 := weight_le h hτ hr hΨ hX ⟨hpos, hlt⟩
  have h2 : y * (1 - F.A (0, y)) ≤ 4 * c ^ 2 * y ^ 2 * (1 - y) ^ 2 := by
    rw [← weight_mul F hlt]
    exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)
  have h3 : 0 ≤ 4 * c ^ 2 * y * ((1 - y) + y ^ 2 * (2 - y)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc2) hpos.le)
      (add_nonneg (sub_pos.2 hlt).le (mul_nonneg (sq_nonneg y) (by linarith)))
  by_contra hcon
  have h4 : y * (4 * c ^ 2) < y * (1 - F.A (0, y)) :=
    mul_lt_mul_of_pos_left (by linarith [not_le.1 hcon]) hpos
  linarith

end
end Theory.AdSRegular
