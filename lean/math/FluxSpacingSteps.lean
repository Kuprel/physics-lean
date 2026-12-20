import math.FluxSpacing

/-!
# Two reference sequences for the three-order test

A pure power gives zero spacing. Multiplying by the rising factorial
in place of a power gives an exactly computable spacing independent
of the initial charge. Both retain the same outer radius.
-/
namespace Theory.Giant.Comparison.Harmonics
noncomputable section
set_option autoImplicit false
open Droplet Sea.FiniteRank Filter Topology

def continuousRef (N k q : ℕ) :=
  (1+Flux.cell N)^q * radiusSq N k ^ q

def discreteRef (N k q : ℕ) :=
  (1+Flux.cell N)^q * scaled N k q

variable {N k q : ℕ} {a : ℝ} {K : ℕ → ℕ}

theorem ref_limits (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (q : ℕ) :
    Tendsto (fun N => continuousRef N (K N) q) atTop (𝓝 ((1-a)^q)) ∧
    Tendsto (fun N => discreteRef N (K N) q) atTop (𝓝 ((1-a)^q)) := by
  have t := (Flux.cell_zero.const_add 1).pow q
  rw [add_zero,one_pow] at t
  constructor
  · simpa only [one_mul] using! t.mul ((e.const_sub 1).pow q)
  simpa only [one_mul] using! t.mul (scaled_limit e q)

theorem continuous_ratio (h : continuousRef N k q ≠ 0) :
    ratio (continuousRef N k) q = (1+Flux.cell N)*radiusSq N k := by
  rw [ratio,div_eq_iff h,continuousRef,continuousRef,pow_succ,pow_succ]
  ring

theorem discrete_ratio (h : discreteRef N k q ≠ 0) :
    ratio (discreteRef N k) q =
      (1+Flux.cell N) * (radiusSq N k + ((q:ℝ)+1)*Flux.cell N) := by
  rw [ratio,div_eq_iff h,discreteRef,discreteRef,pow_succ,Sea.FiniteRank.scaled,
    Sea.FiniteRank.scaled,ladder,Flux.cell]
  ring

theorem continuous_gap (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a))
    (h : a < 1) (q : ℕ) :
    ∀ᶠ N in atTop, gap (continuousRef N (K N)) q = 0 := by
  have t (j : ℕ) := (ref_limits e j).1.eventually_ne (pow_ne_zero _ (sub_pos.mpr h).ne')
  filter_upwards [t q,t (q+1)] with N v w
  rw [gap,continuous_ratio v,continuous_ratio w,sub_self]

theorem discrete_gap (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a))
    (h : a < 1) (q : ℕ) :
    ∀ᶠ N in atTop, gap (discreteRef N (K N)) q = Flux.cell N + Flux.cell N^2 := by
  have t (j : ℕ) := (ref_limits e j).2.eventually_ne (pow_ne_zero _ (sub_pos.mpr h).ne')
  filter_upwards [t q,t (q+1)] with N v w
  rw [gap,discrete_ratio v,discrete_ratio w,Nat.cast_add,Nat.cast_one]
  ring

theorem displaced (u : 4 ≤ q) :
    Tendsto (fun N : ℕ => (N:ℝ)^2 * (Flux.shapeFactor (Flux.cell N) q ^ 2 -
      (1+Flux.cell N)^q)) atTop (𝓝 0) := by
  have f := Flux.cell_zero
  have h := f.const_add 1
  rw [add_zero] at h
  have d := f.div h one_ne_zero
  rw [zero_div] at d
  have t := (((h.pow q).mul ((h.inv₀ one_ne_zero).pow 2)).mul
    (d.pow (q-3))).mul ((d.pow (q-1)).sub_const 2)
  rw [zero_pow (by omega : q-3 ≠ 0),mul_zero,zero_mul] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with N hn
  rw [Flux.shapeFactor,mul_pow,← pow_mul (Flux.outer _),Nat.mul_comm q,pow_mul,
    Flux.outer_sq (Flux.cell_pos hn).le]
  simp only [Pi.div_apply]
  have w : (N:ℝ)^2 * (Flux.cell N / (1+Flux.cell N))^(q-1) =
      ((1+Flux.cell N)⁻¹)^2 * (Flux.cell N / (1+Flux.cell N))^(q-3) := by
    rw [show q-1 = 2+(q-3) by omega,pow_add,← mul_assoc,div_pow,
      ← mul_div_assoc,← mul_pow,Flux.cell,mul_inv_cancel₀ (by positivity : (N:ℝ) ≠ 0),
      one_pow,inv_pow,one_div]
  linear_combination -(1+Flux.cell N)^q *
    ((Flux.cell N / (1+Flux.cell N))^(q-1)-2) * w

end
end Theory.Giant.Comparison.Harmonics
