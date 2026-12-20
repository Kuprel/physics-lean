import math.EuclideanWordSUStrings

/-!
# Connected worldsheets: the free energy of the string limit

The large-`N` limits of rows 7l–7n sum over all covering maps of the torus, connected or not.
Their logarithms, the free energies, sum over the connected ones. For `0 < b`,

  `-log φ(b) = ∑_{n ≥ 1} σ(n)/n · e^{-bn}`,

where `φ(b) = ∏_{k ≥ 1} (1 - e^{-bk})` is the Dedekind product of `ThermalEta` and `σ(n)` is the sum
of the divisors of `n` (`log_euler`). The proof expands `-log(1 - e^{-bd}) = ∑_c e^{-bdc}/c`, sums
the double series over all pairs `(d, c)`, and regroups it by the product `n = dc`, a divisor pair
of `n`.

So the large-`N` limit of SU(N) Yang–Mills theory on a torus has free energy
`2 ∑_n σ(n)/n · e^{-nt/2}` (`torusZSU_free_energy`), and for U(N) the U(1) charge adds `log θ(t)`
(`torusZ_free_energy`). In Gross and Taylor's picture `σ(n)` is the number of subgroups of index `n`
in `ℤ²`, the connected `n`-sheeted covers of the torus; each has `n` deck transformations, hence the
weight `1/n`. The factor two counts the orientations. That count is not proved here.
-/
namespace Theory.EuclideanWord.Strings
noncomputable section
set_option autoImplicit false

open Filter Topology Finset
open scoped Nat Real

/-- The term `r^{dc}/c` of the expansion `-log(1 - r^d) = ∑_c r^{dc}/c`. -/
def coverWeight (r : ℝ) (c : ℕ+ × ℕ+) : ℝ := r ^ ((c.1 : ℕ) * (c.2 : ℕ)) / ((c.2 : ℕ) : ℝ)

theorem coverWeight_nonneg {r : ℝ} (hr0 : 0 ≤ r) (c : ℕ+ × ℕ+) : 0 ≤ coverWeight r c :=
  div_nonneg (pow_nonneg hr0 _) (Nat.cast_nonneg _)

theorem coverWeight_summable {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : Summable (coverWeight r) := by
  have hr : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  refine Summable.of_nonneg_of_le (coverWeight_nonneg hr0) (fun c => ?_)
    (summable_prod_mul_pow 1 hr)
  show r ^ ((c.1 : ℕ) * (c.2 : ℕ)) / ((c.2 : ℕ) : ℝ) ≤
    ((c.2 : ℕ) : ℝ) ^ 1 * r ^ ((c.1 : ℕ) * (c.2 : ℕ))
  have h1 : (1 : ℝ) ≤ ((c.2 : ℕ) : ℝ) := by exact_mod_cast c.2.pos
  have hp : 0 ≤ r ^ ((c.1 : ℕ) * (c.2 : ℕ)) := pow_nonneg hr0 _
  rw [pow_one]
  exact (div_le_self hp h1).trans (le_mul_of_one_le_left hp h1)

/-- Summing over `c` gives the logarithm of one factor of the Dedekind product. -/
theorem coverWeight_fiber {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (d : ℕ+) :
    HasSum (fun c : ℕ+ => coverWeight r (d, c)) (-Real.log (1 - r ^ (d : ℕ))) := by
  have hx : |r ^ (d : ℕ)| < 1 := by
    rw [abs_of_nonneg (pow_nonneg hr0 _)]
    exact pow_lt_one₀ hr0 hr1 d.ne_zero
  have h := Real.hasSum_pow_div_log_of_abs_lt_one hx
  refine (hasSum_pnat_iff_hasSum_succ (f := fun n : ℕ => r ^ ((d : ℕ) * n) / (n : ℝ))).mpr
    (h.congr_fun fun n => ?_)
  show r ^ ((d : ℕ) * (n + 1)) / ((n + 1 : ℕ) : ℝ) = (r ^ (d : ℕ)) ^ (n + 1) / ((n : ℝ) + 1)
  rw [pow_mul, Nat.cast_add_one]

/-- Summing over the divisor pairs of `n` gives `σ(n)/n · r^n`. -/
theorem coverWeight_divisors {r : ℝ} (n : ℕ+) :
    HasSum (fun x : Nat.divisorsAntidiagonal (n : ℕ) =>
        coverWeight r (sigmaAntidiagonalEquivProd ⟨n, x⟩))
      ((ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) / ((n : ℕ) : ℝ) * r ^ (n : ℕ)) := by
  have hsum : ∑ x : Nat.divisorsAntidiagonal (n : ℕ),
      coverWeight r (sigmaAntidiagonalEquivProd ⟨n, x⟩) =
        (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) / ((n : ℕ) : ℝ) * r ^ (n : ℕ) := by
    have e1 : ∀ x : Nat.divisorsAntidiagonal (n : ℕ),
        coverWeight r (sigmaAntidiagonalEquivProd ⟨n, x⟩) = r ^ (x.1.1 * x.1.2) / (x.1.2 : ℝ) :=
      fun _ => rfl
    rw [Finset.sum_congr rfl fun x _ => e1 x, Finset.sum_coe_sort (Nat.divisorsAntidiagonal (n : ℕ))
      (fun x : ℕ × ℕ => r ^ (x.1 * x.2) / (x.2 : ℝ))]
    have e2 : ∀ x ∈ Nat.divisorsAntidiagonal (n : ℕ),
        r ^ (x.1 * x.2) / (x.2 : ℝ) = r ^ (n : ℕ) / ((n : ℕ) : ℝ) * (x.1 : ℝ) := by
      intro x hx
      obtain ⟨h1, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
      have hx1 : (x.1 : ℝ) ≠ 0 := by
        have h0 : x.1 ≠ 0 := by
          rintro h
          rw [h, zero_mul] at h1
          exact n.ne_zero h1.symm
        exact_mod_cast h0
      have hn : ((n : ℕ) : ℝ) = (x.1 : ℝ) * x.2 := by exact_mod_cast h1.symm
      rw [h1, hn, div_mul_eq_mul_div, mul_comm (x.1 : ℝ) (x.2 : ℝ), mul_div_mul_right _ _ hx1]
    have e3 : ∑ x ∈ Nat.divisorsAntidiagonal (n : ℕ), (x.1 : ℝ) =
        (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) := by
      rw [Nat.sum_divisorsAntidiagonal (fun a _ => (a : ℝ)), ArithmeticFunction.sigma_one_apply,
        Nat.cast_sum]
    rw [Finset.sum_congr rfl e2, ← Finset.mul_sum, e3]
    ring
  rw [← hsum]
  exact hasSum_fintype _

/-- **Connected worldsheets.** For `0 < b`, `-log φ(b) = ∑_{n ≥ 1} σ(n)/n · e^{-bn}`, where `φ` is
the Dedekind product and `σ(n)` the sum of the divisors of `n`. -/
theorem log_euler {b : ℝ} (hb : 0 < b) :
    HasSum (fun n : ℕ+ =>
        (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) / ((n : ℕ) : ℝ) * Real.exp (-b) ^ (n : ℕ))
      (-Real.log (ThermalCircle.euler b)) := by
  have hr0 : 0 ≤ Real.exp (-b) := (Real.exp_pos _).le
  have hr1 : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hS := (coverWeight_summable hr0 hr1).hasSum
  have h1 := hS.prod_fiberwise (coverWeight_fiber hr0 hr1)
  have h2 := HasSum.sigma ((sigmaAntidiagonalEquivProd.hasSum_iff).mpr hS)
    (coverWeight_divisors (r := Real.exp (-b)))
  have h3 : HasProd (fun n : ℕ => 1 - Real.exp (-b) ^ (n + 1))
      (Real.exp (-∑' c, coverWeight (Real.exp (-b)) c)) := by
    have h4 := h1.neg.rexp
    have e : (Real.exp ∘ fun d : ℕ+ => -(-Real.log (1 - Real.exp (-b) ^ (d : ℕ)))) =
        fun d : ℕ+ => 1 - Real.exp (-b) ^ (d : ℕ) := by
      funext d
      have hpos : 0 < 1 - Real.exp (-b) ^ (d : ℕ) := sub_pos.mpr (pow_lt_one₀ hr0 hr1 d.ne_zero)
      show Real.exp (-(-Real.log (1 - Real.exp (-b) ^ (d : ℕ)))) = 1 - Real.exp (-b) ^ (d : ℕ)
      rw [neg_neg]
      exact Real.exp_log hpos
    rw [e] at h4
    exact (hasProd_pnat_iff_hasProd_succ (f := fun n : ℕ => 1 - Real.exp (-b) ^ n)).mp h4
  have h5 : HasProd (fun n : ℕ => 1 - Real.exp (-b) ^ (n + 1)) (ThermalCircle.euler b) :=
    (ThermalCircle.euler_product hb).congr_fun fun n => by rw [level_eq]
  have he : ThermalCircle.euler b = Real.exp (-∑' c, coverWeight (Real.exp (-b)) c) :=
    h5.unique h3
  rw [he, Real.log_exp, neg_neg]
  exact h2

/-- Euler's product in exponential form: all diagrams are generated by the connected terms. -/
theorem diagrams_exp {b : ℝ} (hb : 0 < b) :
    ∑' δ : Diagram, Real.exp (-b) ^ size δ = Real.exp (∑' n : ℕ+,
      (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) / ((n : ℕ) : ℝ) * Real.exp (-b) ^ (n : ℕ)) := by
  rw [(log_euler hb).tsum_eq, diagrams_euler hb, Real.exp_neg, Real.exp_log (euler_pos hb)]

/-- **The free energy of the SU(N) limit** is a sum over connected worldsheets: `σ(n)/n` for each
degree `n`, in each of two orientations. -/
theorem torusZSU_free_energy {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N => Real.log (torusZSU N t)) atTop
      (𝓝 (2 * ∑' n : ℕ+, (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) / ((n : ℕ) : ℝ) *
        Real.exp (-(t / 2)) ^ (n : ℕ))) := by
  have he := euler_pos (half_pos ht)
  have hL : 0 < (ThermalCircle.euler (t / 2))⁻¹ ^ 2 := by positivity
  have h := (Real.continuousAt_log hL.ne').tendsto.comp (torusZSU_tendsto ht)
  have e : Real.log ((ThermalCircle.euler (t / 2))⁻¹ ^ 2) =
      2 * ∑' n : ℕ+, (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) / ((n : ℕ) : ℝ) *
        Real.exp (-(t / 2)) ^ (n : ℕ) := by
    rw [Real.log_pow, Real.log_inv, ← (log_euler (half_pos ht)).tsum_eq, Nat.cast_ofNat]
  rw [e] at h
  exact h

/-- The free energy of the U(N) limit: the U(1) charge plus the connected worldsheets. -/
theorem torusZ_free_energy {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N => Real.log (torusZ N t)) atTop
      (𝓝 (Real.log (∑' m : ℤ, Winding.fluxWeight t m) +
        2 * ∑' n : ℕ+, (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) / ((n : ℕ) : ℝ) *
          Real.exp (-(t / 2)) ^ (n : ℕ))) := by
  have he := euler_pos (half_pos ht)
  have hθ : 0 < ∑' m : ℤ, Winding.fluxWeight t m :=
    (Winding.fluxWeight_summable ht).tsum_pos (fun m => (Winding.fluxWeight_pos t m).le) 0
      (Winding.fluxWeight_pos t 0)
  have hL : 0 < stringZ t := div_pos hθ (pow_pos he 2)
  have h := (Real.continuousAt_log hL.ne').tendsto.comp (torusZ_tendsto_bosons ht)
  have e : Real.log (stringZ t) = Real.log (∑' m : ℤ, Winding.fluxWeight t m) +
      2 * ∑' n : ℕ+, (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) / ((n : ℕ) : ℝ) *
        Real.exp (-(t / 2)) ^ (n : ℕ) := by
    rw [stringZ, Real.log_div hθ.ne' (pow_pos he 2).ne', Real.log_pow,
      (log_euler (half_pos ht)).tsum_eq, Nat.cast_ofNat]
    ring
  rw [e] at h
  exact h

end
end Theory.EuclideanWord.Strings
