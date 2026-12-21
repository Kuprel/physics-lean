import math.SingletDiagrams
import math.RankPowers

/-!
# All inverse rank coefficients for bilocal singlet words

The coefficient attached to each contraction depends only on its
number of closed colour lines. The first correction comes from exactly
one lost line. At higher orders a single contraction may contribute to
infinitely many orders because the adjoint dimension is N² − 1.
-/
namespace Theory.SingletLoops
noncomputable section
set_option autoImplicit false
open SingletClusters SingletMinor SingletLeading BosonPermanent RankPowers
open Filter Topology
open scoped InnerProductSpace

variable {ι : Type} [Fintype ι] (r : ι → ℕ) (v : ι → ℂ)

def terms (N : ℕ) : ℂ := ∑ i, (power (r i) N : ℂ) * v i

def orders (j : ℕ) : ℂ := ∑ i, (coeff (r i) j : ℂ) * v i

theorem distribute (N h : ℕ) :
    (N:ℂ)^(2*h) * (terms r v N -
      ∑ j ∈ Finset.range (h+1), orders r v j / (N:ℂ)^(2*j)) =
    ∑ i, (PlanarRates.err (power (r i)) (coeff (r i)) h N : ℂ) * v i := by
  unfold terms orders
  simp_rw [Finset.sum_div]
  rw [Finset.sum_comm,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [PlanarRates.err,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,
    Complex.ofReal_sub,Complex.ofReal_sum,Complex.ofReal_div,mul_assoc,sub_mul,Finset.sum_mul]
  simp only [mul_div_right_comm]

theorem all_orders (h : ℕ) :
    Tendsto (fun N : ℕ => (N:ℂ)^(2*h) * (terms r v N -
      ∑ j ∈ Finset.range (h+1), orders r v j / (N:ℂ)^(2*j))) atTop (𝓝 0) := by
  simp_rw [distribute]
  have s (i : ι) (_ : i ∈ Finset.univ) := (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (RankPowers.remainder h (r i))).mul_const (v i)
  simpa only [Function.comp_def,Complex.ofReal_zero,zero_mul,Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ s

theorem one_order :
    Tendsto (fun N : ℕ => (N:ℂ)^2 * (terms r v N - orders r v 0)) atTop (𝓝 (orders r v 1)) := by
  have t := (all_orders r v 1).add_const (orders r v 1)
  rw [zero_add] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N h
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.mul_zero,mul_one,
    pow_zero,div_one]
  have n : (N:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  field_simp
  ring

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {k : ℕ} (x y : Slots k → H)

def coefficient (j : ℕ) : ℂ :=
  orders (deficit (k := k)) (value (propagator x y)) j

def gram (N : ℕ) : ℂ := ⟪scaled (N^2-1) x,scaled (N^2-1) y⟫_ℂ

theorem at_rank {N : ℕ} (n : 2 ≤ N) :
    gram x y N = terms (deficit (k := k)) (value (propagator x y)) N := by
  have h : 0 < N^2-1 := Nat.sub_pos_of_lt (by nlinarith)
  simp only [gram,exact_gram h,series,terms,power,Complex.ofReal_pow,Complex.ofReal_inv,
    Complex.ofReal_natCast]

theorem expansion (h : ℕ) :
    Tendsto (fun N : ℕ => (N:ℂ)^(2*h) * (gram x y N -
      ∑ j ∈ Finset.range (h+1), coefficient x y j / (N:ℂ)^(2*j))) atTop (𝓝 0) := by
  refine (all_orders (deficit (k := k)) (value (propagator x y)) h).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N n
  rw [at_rank x y n]
  rfl

theorem free :
    coefficient x y 0 = permanent (particle x) (particle y) := by
  have a : Tendsto (gram x y) atTop (𝓝 (coefficient x y 0)) := by
    simpa using (expansion x y 0).add_const (coefficient x y 0)
  have u : Tendsto (fun N : ℕ => N^2-1) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (k+1)] with N n
    have h : N ≤ N^2 := by nlinarith
    omega
  rw [← sym_inner]
  exact tendsto_nhds_unique a (((strong x).inner (𝕜 := ℂ) (strong y)).comp u)

omit [CompleteSpace H] in
theorem one_line :
    coefficient x y 1 = ∑ u : Wick k, if deficit u = 1 then value (propagator x y) u else 0 := by
  apply Finset.sum_congr rfl
  intro u _
  cases h : deficit u with
  | zero => simp [coeff]
  | succ j => cases j <;> simp [coeff]

theorem first_correction :
    Tendsto (fun N : ℕ => (N:ℂ)^2 * (gram x y N - permanent (particle x) (particle y)))
      atTop (𝓝 (coefficient x y 1)) := by
  rw [← free]
  refine (one_order (deficit (k := k)) (value (propagator x y))).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N n
  rw [at_rank x y n]
  rfl

end
end Theory.SingletLoops
