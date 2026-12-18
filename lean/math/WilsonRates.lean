import math.WilsonDyadic
import math.WilsonBootstrap

/-!
# Rates from rational grids and competing exponentials

Dyadic testing on grids of spacing 2k/t gives a dense set of positive
rates. Comparing exponential estimates in opposite directions then
bounds the scale of any successful doubling test from below.
-/

set_option autoImplicit false

namespace Theory.WilsonDyadic
noncomputable section
open Set Real Filter Topology

/-- There is no discretization loss in a spectral interval obtained
by taking the union over rational grids. -/
theorem between_rates {x y : ℝ} (hx : 0 < x) (h : x < y) :
    ∃ k t : ℕ, 0 < k ∧ 0 < t ∧ x < rate ((2*k:ℕ)/(t:ℝ)) ∧ rate ((2*k:ℕ)/(t:ℝ)) < y := by
  have a := log_pos (by norm_num : (1:ℝ) < 2)
  obtain ⟨q,v,w⟩ := exists_rat_btwn
    (div_lt_div_of_pos_right h (show 0 < log 2/2 by positivity))
  have p : (0:ℚ) < q := by exact_mod_cast (lt_trans (by positivity : (0:ℝ) < x / (log 2/2)) v)
  have j : 0 < q.num := Rat.num_pos.mpr p
  have u : 0 < q.num.toNat := by omega
  refine ⟨q.den,q.num.toNat,q.den_pos,u,?_⟩
  have e : rate ((2*q.den:ℕ)/(q.num.toNat:ℝ)) = q * (log 2/2) := by
    rw [rate, Rat.cast_def]
    push_cast
    rw [show (q.num.toNat:ℝ) = (q.num:ℝ) by exact_mod_cast Int.toNat_of_nonneg j.le]
    have : 0 < (q.den:ℝ) := by exact_mod_cast q.den_pos
    have : 0 < (q.num:ℝ) := by exact_mod_cast j
    field_simp
  rw [e]
  exact ⟨(div_lt_iff₀ (by positivity)).mp v,(lt_div_iff₀ (by positivity)).mp w⟩

open WilsonBootstrap

/-- If the two bounds hold on a box, a successful starting size cannot
be too small. Sizes above the box itself need no estimate. -/
theorem lower_size {n q D P : ℕ+} {R : ℝ} (r : 0 < R) (p : 2 ≤ P.val)
    (e : 2*q.val = P.val*D.val)
    (b : n ≤ q → exp (-(2*R)*P.val) < exp (-exponent*q.val/(2*n.val))) :
    min 1 (exponent / (8*R)) * D.val < (n.val:ℝ) := by
  have np : (0:ℝ) < n.val := by exact_mod_cast n.pos
  have dp : (0:ℝ) < D.val := by exact_mod_cast D.pos
  by_cases h : n ≤ q
  · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right _ _) dp.le)
    have v := (lt_div_iff₀ (by positivity)).mp (exp_lt_exp.mp (b h))
    have u : 2*(q.val:ℝ) = P.val*D.val := by exact_mod_cast e
    have z : 0 < (P.val:ℝ) := by exact_mod_cast P.pos
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    apply lt_of_mul_lt_mul_left _ z.le
    linarith only [v,congrArg (exponent * ·) u]
  · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_left _ _) dp.le)
    rw [one_mul]
    have v := Nat.mul_le_mul_right D.val p
    change ¬ n.val ≤ q.val at h
    exact_mod_cast (show D.val < n.val by omega)

/-- Logarithmic growth, uniformly in the second index. -/
def LogSlope (d : ℕ → ℕ) (β : ℕ → ℕ → ℝ) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ m, |β n m / log (d n : ℝ) - b| < ε

variable {d : ℕ → ℕ} {β : ℕ → ℕ → ℝ} {b : ℝ}

theorem slope_of_affine (hd : StrictMono d) (c : ℝ)
    (u : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ m,
      |β n m - (c + b * log (d n : ℝ))| ≤ ε * log (d n : ℝ)) :
    LogSlope d β b := by
  have v : Tendsto (fun n => log (d n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hd.tendsto_atTop)
  intro ε h
  have j : 0 < ε/2 := by positivity
  filter_upwards [u _ j,v.eventually (eventually_gt_atTop (|c|/(ε/2))),
    v.eventually (eventually_gt_atTop 0)] with n a t l
  intro m
  have g := (div_lt_iff₀ j).mp t
  rw [abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ l]
    linarith only [(abs_le.mp (a m)).1,g,neg_le_abs c]
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ l]
    linarith only [(abs_le.mp (a m)).2,g,le_abs_self c]

theorem LogSlope.exp_lower (u : LogSlope d β b) (hd : StrictMono d)
    {a c : ℝ} (h : 0 < a) (p : a*b < 1) (r : 0 < c) :
    ∀ᶠ n in atTop, ∀ m, exp (a * β n m) < c * (d n : ℝ) := by
  have v : Tendsto (fun n => log (d n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hd.tendsto_atTop)
  have j : 0 < (1-a*b)/2 := by linarith
  have t : 0 < (1-a*b)/2/a := by positivity
  filter_upwards [u _ t,v.eventually (eventually_gt_atTop (-log c / ((1-a*b)/2))),
    v.eventually (eventually_gt_atTop 0)] with n x y z
  intro m
  have k := (lt_div_iff₀ h).mp (abs_lt.mp (x m)).2
  have q : (0:ℝ) < d n := by
    by_contra! f
    rw [le_antisymm f (Nat.cast_nonneg _),log_zero] at z
    exact lt_irrefl _ z
  rw [← lt_log_iff_exp_lt (by positivity),log_mul r.ne' q.ne']
  have l := mul_lt_mul_of_pos_right k z
  rw [mul_right_comm,sub_mul,div_mul_cancel₀ _ z.ne'] at l
  linarith only [l,(div_lt_iff₀ j).mp y]


end
end Theory.WilsonDyadic
