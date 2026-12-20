import math.D3ProjectionTail
import math.D3LightScaling

/-!
# The part of the traceless projection beyond all algebraic orders

The finite-rank norm ratio for a fixed drop of q units is the
q-th power of the reciprocal geometric factor, times a correction
which tends to one faster than any fixed power of 1/N.
-/
namespace Theory.Giant.Sea.FiniteRank
noncomputable section
set_option autoImplicit false
open Filter Topology

def correction (N k q : ℕ) :=
  (1+(N:ℝ)⁻¹)^q * retained N (k-q) / retained N k

variable {K : ℕ → ℕ} {a : ℝ}

theorem geometric_limit (q : ℕ) :
    Tendsto (fun N : ℕ => (1+(N:ℝ)⁻¹)^q) atTop (𝓝 1) := by
  have e : Tendsto (fun N : ℕ => (N:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa only [add_zero,one_pow] using (e.const_add 1).pow q

theorem retained_rate (h : ∀ᶠ N in atTop, K N ≤ N) (g : Tendsto K atTop atTop)
    (p : 0 < a) (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (m q : ℕ) :
    Tendsto (fun N : ℕ => (N:ℝ)^m *
      ((1+(N:ℝ)⁻¹)^q * retained N (K N-q) - retained N (K N))) atTop (𝓝 0) := by
  induction q with
  | zero => simp
  | succ r ih =>
    have t := (geometric_limit r).mul (top_negligible p (lower_density g e r) m)
    rw [mul_zero] at t
    have d := ih.sub t
    rw [sub_zero] at d
    apply d.congr'
    filter_upwards [h,g.eventually (eventually_gt_atTop r)] with N hn b
    have step := retained_step (N := N) (k := K N - (r+1)) (by omega)
    rw [show K N - (r+1) + 1 = K N-r by omega] at step
    rw [step,pow_succ]
    ring

theorem correction_rate (h : ∀ᶠ N in atTop, K N ≤ N) (g : Tendsto K atTop atTop)
    (p : 0 < a) (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (m q : ℕ) :
    Tendsto (fun N : ℕ => (N:ℝ)^m * (correction N (K N) q - 1)) atTop (𝓝 0) := by
  have t := (retained_rate h g p e m q).div (growing h g e) (Real.exp_pos _).ne'
  rw [zero_div] at t
  apply t.congr'
  filter_upwards [h,g.eventually (eventually_ge_atTop 2)] with N hn b
  have u : retained N (K N) ≠ 0 := ne_of_gt (lt_trans (by norm_num) (third b hn))
  simp only [Pi.div_apply]
  rw [correction,mul_div_assoc,sub_div,div_self u]

end
end Theory.Giant.Sea.FiniteRank
