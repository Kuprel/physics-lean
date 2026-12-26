import math.WilsonRates

/-!
# Bare attenuation under logarithmic running

At fixed physical separation the exponential beats every fixed
power of the inverse mesh, uniformly over the periodic volumes.
-/

set_option autoImplicit false

namespace Theory.WilsonDyadic
noncomputable section
open Real Filter Topology

variable {d : ℕ → ℕ} {β : ℕ → ℕ → ℝ} {b a : ℝ}

theorem LogSlope.envelope (u : LogSlope d β b) (hd : StrictMono d) (p : 0 < b) :
    ∀ᶠ n in atTop, ∀ m, 1 ≤ β n m ∧ β n m ≤ 2*b*log (d n : ℝ) := by
  have v : Tendsto (fun n => log (d n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hd.tendsto_atTop)
  filter_upwards [u (b/2) (by positivity),v.eventually (eventually_gt_atTop (2/b))]
    with n x y
  have j : 0 < log (d n : ℝ) := lt_trans (by positivity) y
  have w := (div_lt_iff₀ p).mp y
  intro m
  obtain ⟨a,c⟩ := abs_lt.mp (x m)
  constructor
  · have l := (lt_div_iff₀ j).mp (lt_sub_iff_add_lt.mp a)
    linarith only [l,w]
  · have l := (div_lt_iff₀ j).mp (sub_lt_iff_lt_add.mp c)
    linarith only [l,w]

theorem log_sq_limit (hd : StrictMono d) :
    Tendsto (fun n => log (d n : ℝ)^2 / (d n : ℝ)) atTop (𝓝 0) := by
  have v : Tendsto (fun n => (d n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hd.tendsto_atTop
  apply ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (tendsto_log_atTop.comp v)).congr'
  filter_upwards [v.eventually (eventually_gt_atTop 0)] with n q
  simp only [Function.comp_apply,exp_neg,exp_log q,div_eq_mul_inv]

theorem LogSlope.walk_scale (u : LogSlope d β b) (hd : StrictMono d)
    (p : 0 < b) (g : 0 < a) (k : ℕ) :
    ∀ᶠ n in atTop, ∀ m, 1 ≤ β n m ∧
      ∀ h : ℝ, d n ≤ h → (d n : ℝ)^k * exp (-a*h / β n m) ≤ (d n : ℝ)⁻¹ := by
  have t := ((log_sq_limit hd).const_mul ((k+1:ℕ) * (2*b)))
  rw [mul_zero] at t
  filter_upwards [u.envelope hd p,t.eventually (gt_mem_nhds g),
    hd.tendsto_atTop.eventually (eventually_gt_atTop 1)] with n h y z
  have q : (1:ℝ) < d n := by exact_mod_cast z
  have l := log_pos q
  have r := zero_lt_one.trans q
  change ((k+1:ℕ):ℝ) * (2*b) * (log (d n : ℝ)^2 / d n) < a at y
  rw [← mul_div_assoc,div_lt_iff₀ r] at y
  intro m
  obtain ⟨v,w⟩ := h m
  refine ⟨v,?_⟩
  intro x e
  have j := mul_le_mul_of_nonneg_left w
    (show 0 ≤ ((k+1:ℕ):ℝ) * log (d n : ℝ) by positivity)
  have c : -a*x/β n m ≤ -(((k+1:ℕ):ℝ) * log (d n : ℝ)) := by
    rw [div_le_iff₀ (zero_lt_one.trans_le v)]
    linarith only [y,j,mul_le_mul_of_nonneg_left e g.le]
  apply (mul_le_mul_of_nonneg_left (exp_le_exp.mpr c) (by positivity)).trans
  rw [exp_neg,exp_natCast_mul,exp_log r,pow_succ]
  exact le_of_eq (by field_simp)

theorem LogSlope.walk_eventually (u : LogSlope d β b) (hd : StrictMono d)
    (p : 0 < b) (g : 0 < a) (k : ℕ) {ε : ℝ} (z : 0 < ε) :
    ∀ᶠ n in atTop, ∀ m, 1 ≤ β n m ∧
      ∀ h : ℝ, d n ≤ h → (d n : ℝ)^k * exp (-a*h / β n m) < ε := by
  have v : Tendsto (fun n => (d n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hd.tendsto_atTop
  filter_upwards [u.walk_scale hd p g k,v.inv_tendsto_atTop.eventually (gt_mem_nhds z)]
    with n h y
  exact fun m => ⟨(h m).1,fun x e => ((h m).2 x e).trans_lt y⟩


end
end Theory.WilsonDyadic
