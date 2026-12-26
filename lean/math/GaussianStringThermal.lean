import math.GaussianStringKernel
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Free Gaussian string III: the excited states and the order of limits

In the free lattice string with `r` links observed over Euclidean time `t` (its amplitude `W` is
defined in `math.GaussianString`, its frequencies in `math.GaussianStringCot`), the excited states
of the normal modes contribute `-thermalSum r t` to `log W(r, t)`, where

  `thermalSum r t = ∑_{j=1}^{r-1} log(1 - e^{-2 t ω(r, j)})`.

The force at physical separation `R` and time extent `T`, with `d` links per unit length, contains
the mixed second difference `thermalDiff R T d` of `thermalSum` at `r = Rd`, `t = Td`, multiplied
by `d²`. This file proves that this excited-state part has a finite continuum limit and that the
limit disappears as `T → ∞`, in exactly this order.

Main results, for natural numbers `R, T ≥ 1`.

* `tendsto_thermalDiff`: `d² · thermalDiff R T d → thermalLimit R T` as `d → ∞`, where
  `thermalLimit R T = ∑_{j ≥ 1} -(π j/R²) · thermalKernel(π j T/R)` (`thermalTerm`). The proof
  writes each mode's contribution by the mean value theorem twice (`mixed_eq`), bounds it by a
  summable sequence `C j e^{-(T/R) j}` uniformly in `d` (`abs_sq_mixed_le`), and applies Tannery's
  theorem (`tendsto_tsum_of_dominated_convergence`). The top mode `j = Rd` of the longer string is
  separately exponentially small (`abs_edge_le`).
* `tendsto_thermalLimit`: `thermalLimit R T → 0` as `T → ∞`, again by dominated convergence.
* `thermalLimit_pos`: `thermalLimit R T > 0`. At every finite `T` the excited states raise the
  continuum force above its zero-temperature value; they are removed only by the second limit
  `T → ∞`, taken after `d → ∞`.

These are statements about a free (Gaussian) lattice string only. Nothing is claimed about
Yang–Mills theory or any gauge theory.
-/

namespace Theory.GaussianString
noncomputable section
set_option autoImplicit false

open Real Filter Topology Finset

/-! ## Definitions -/

/-- Excited-state part of `-log W(r, t)`: `∑_{j=1}^{r-1} log(1 - e^{-2 t ω(r, j)})`. -/
def thermalSum (r t : ℕ) : ℝ := ∑ j ∈ Ico 1 r, thermal ((t : ℝ) * freq r j)

/-- Mixed second difference of `thermalSum` at `r = Rd`, `t = Td`: the excited-state contribution
to the logarithm of the Creutz-type ratio, before multiplication by `d²`. -/
def thermalDiff (R T d : ℕ) : ℝ :=
  thermalSum (R * d + 1) (T * d + 1) - thermalSum (R * d + 1) (T * d) -
    thermalSum (R * d) (T * d + 1) + thermalSum (R * d) (T * d)

/-- Contribution of mode `j` (`1 ≤ j < Rd`) to `thermalDiff R T d`. -/
def mixed (R T d j : ℕ) : ℝ :=
  thermal (((T * d + 1 : ℕ) : ℝ) * freq (R * d + 1) j) -
    thermal (((T * d : ℕ) : ℝ) * freq (R * d + 1) j) -
    thermal (((T * d + 1 : ℕ) : ℝ) * freq (R * d) j) + thermal (((T * d : ℕ) : ℝ) * freq (R * d) j)

/-- Contribution of the top mode `j = Rd`, present only in the string with `Rd + 1` links. -/
def edge (R T d : ℕ) : ℝ :=
  thermal (((T * d + 1 : ℕ) : ℝ) * freq (R * d + 1) (R * d)) -
    thermal (((T * d : ℕ) : ℝ) * freq (R * d + 1) (R * d))

/-- Continuum limit of `d² · mixed R T d j`: `-(π j/R²) · thermalKernel(T π j/R)`. -/
def thermalTerm (R T j : ℕ) : ℝ := -(π * j / R ^ 2) * thermalKernel (T * (π * j / R))

/-- Continuum limit of the excited-state part of the force at time extent `T`. -/
def thermalLimit (R T : ℕ) : ℝ := ∑' j, thermalTerm R T j

/-- `d² · mixed R T d j` for `1 ≤ j < Rd`, extended by zero. -/
def mainTerm (R T d j : ℕ) : ℝ := if j ∈ Ico 1 (R * d) then (d : ℝ) ^ 2 * mixed R T d j else 0

/-! ## Elementary estimates for the frequencies -/

/-- `|D · 2 sin(K/(2(RD + c))) - K/R| ≤ (K³/24 + Kc)/D`. -/
theorem abs_mul_two_sin_sub_le {K R D c : ℝ} (hK : 0 ≤ K) (hR : 1 ≤ R) (hD : 1 ≤ D)
    (hc : 0 ≤ c) :
    |D * (2 * sin (K / (2 * (R * D + c)))) - K / R| ≤ (K ^ 3 / 24 + K * c) / D := by
  have hD0 : 0 < D := by linarith
  have hR0 : 0 < R := by linarith
  have hRD : D ≤ R * D := by nlinarith
  have hQ : 0 < R * D + c := by linarith
  have hx0 : 0 ≤ K / (2 * (R * D + c)) := by positivity
  have hx1 : K / (2 * (R * D + c)) ≤ K / (2 * D) :=
    div_le_div_of_nonneg_left hK (by positivity) (by linarith)
  have hs := abs_sub_sin_le (K / (2 * (R * D + c)))
  rw [abs_of_nonneg hx0] at hs
  have hcube : (K / (2 * (R * D + c))) ^ 3 ≤ (K / (2 * D)) ^ 3 := pow_le_pow_left₀ hx0 hx1 3
  have hA : |2 * D * (sin (K / (2 * (R * D + c))) - K / (2 * (R * D + c)))| ≤
      K ^ 3 / 24 / D := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * D), abs_sub_comm]
    calc 2 * D * |K / (2 * (R * D + c)) - sin (K / (2 * (R * D + c)))|
        ≤ 2 * D * ((K / (2 * (R * D + c))) ^ 3 / 6) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ 2 * D * ((K / (2 * D)) ^ 3 / 6) := by gcongr
      _ = K ^ 3 / 24 / D / D := by field
      _ ≤ K ^ 3 / 24 / D := div_le_self (by positivity) hD
  have hP : K * c / (R * (R * D + c)) ≤ K * c / D := by
    apply div_le_div_of_nonneg_left (by positivity) hD0
    have : R * D + c ≤ R * (R * D + c) := le_mul_of_one_le_left hQ.le hR
    linarith
  have hP0 : 0 ≤ K * c / (R * (R * D + c)) := by positivity
  have hsplit : D * (2 * sin (K / (2 * (R * D + c)))) - K / R =
      2 * D * (sin (K / (2 * (R * D + c))) - K / (2 * (R * D + c))) -
        K * c / (R * (R * D + c)) := by
    field
  have esplit : (K ^ 3 / 24 + K * c) / D = K ^ 3 / 24 / D + K * c / D := by ring
  obtain ⟨hA1, hA2⟩ := abs_le.mp hA
  rw [hsplit, esplit, abs_le]
  constructor <;> linarith

theorem tendsto_mul_two_sin {K R c : ℝ} (hK : 0 ≤ K) (hR : 1 ≤ R) (hc : 0 ≤ c) :
    Tendsto (fun d : ℕ => (d : ℝ) * (2 * sin (K / (2 * (R * d + c))))) atTop (𝓝 (K / R)) := by
  apply tendsto_of_abs_sub_le (C := K ^ 3 / 24 + K * c)
  filter_upwards [eventually_ge_atTop 1] with d hd
  exact abs_mul_two_sin_sub_le hK hR (by exact_mod_cast hd) hc

/-- `|D² (2 sin(K/(2(RD + 1))) - 2 sin(K/(2RD))) + K/R²| ≤ (K + K³/12)/D`. -/
theorem abs_sq_mul_sub_le {K R D : ℝ} (hK : 0 ≤ K) (hR : 1 ≤ R) (hD : 1 ≤ D) :
    |D ^ 2 * (2 * sin (K / (2 * (R * D + 1))) - 2 * sin (K / (2 * (R * D)))) + K / R ^ 2| ≤
      (K + K ^ 3 / 12) / D := by
  have hD0 : 0 < D := by linarith
  have hR0 : 0 < R := by linarith
  have hRD : D ≤ R * D := by nlinarith
  have hx0 : 0 ≤ K / (2 * (R * D)) := by positivity
  have hx1 : 0 ≤ K / (2 * (R * D + 1)) := by positivity
  have hx10 : K / (2 * (R * D + 1)) ≤ K / (2 * (R * D)) :=
    div_le_div_of_nonneg_left hK (by positivity) (by linarith)
  have hxD : K / (2 * (R * D)) ≤ K / (2 * D) :=
    div_le_div_of_nonneg_left hK (by positivity) (by linarith)
  have s0 := abs_sub_sin_le (K / (2 * (R * D)))
  have s1 := abs_sub_sin_le (K / (2 * (R * D + 1)))
  rw [abs_of_nonneg hx0] at s0
  rw [abs_of_nonneg hx1] at s1
  have c0 : (K / (2 * (R * D))) ^ 3 ≤ (K / (2 * D)) ^ 3 := pow_le_pow_left₀ hx0 hxD 3
  have c1 : (K / (2 * (R * D + 1))) ^ 3 ≤ (K / (2 * D)) ^ 3 :=
    pow_le_pow_left₀ hx1 (hx10.trans hxD) 3
  have ecube : 2 * D ^ 2 * ((K / (2 * D)) ^ 3 / 6) = K ^ 3 / 24 / D := by field
  have b0 : |2 * D ^ 2 * (sin (K / (2 * (R * D))) - K / (2 * (R * D)))| ≤ K ^ 3 / 24 / D := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * D ^ 2), abs_sub_comm, ← ecube]
    calc 2 * D ^ 2 * |K / (2 * (R * D)) - sin (K / (2 * (R * D)))|
        ≤ 2 * D ^ 2 * ((K / (2 * (R * D))) ^ 3 / 6) :=
          mul_le_mul_of_nonneg_left s0 (by positivity)
      _ ≤ 2 * D ^ 2 * ((K / (2 * D)) ^ 3 / 6) := by gcongr
  have b1 : |2 * D ^ 2 * (sin (K / (2 * (R * D + 1))) - K / (2 * (R * D + 1)))| ≤
      K ^ 3 / 24 / D := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * D ^ 2), abs_sub_comm, ← ecube]
    calc 2 * D ^ 2 * |K / (2 * (R * D + 1)) - sin (K / (2 * (R * D + 1)))|
        ≤ 2 * D ^ 2 * ((K / (2 * (R * D + 1))) ^ 3 / 6) :=
          mul_le_mul_of_nonneg_left s1 (by positivity)
      _ ≤ 2 * D ^ 2 * ((K / (2 * D)) ^ 3 / 6) := by gcongr
  have e : D ^ 2 * (2 * sin (K / (2 * (R * D + 1))) - 2 * sin (K / (2 * (R * D)))) + K / R ^ 2 =
      K / (R ^ 2 * (R * D + 1)) +
        (2 * D ^ 2 * (sin (K / (2 * (R * D + 1))) - K / (2 * (R * D + 1))) -
          2 * D ^ 2 * (sin (K / (2 * (R * D))) - K / (2 * (R * D)))) := by
    field
  have hfirst : K / (R ^ 2 * (R * D + 1)) ≤ K / D := by
    apply div_le_div_of_nonneg_left hK hD0
    have : R * D + 1 ≤ R ^ 2 * (R * D + 1) :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ hR)
    linarith
  have hfirst0 : 0 ≤ K / (R ^ 2 * (R * D + 1)) := by positivity
  have esplit : (K + K ^ 3 / 12) / D = K / D + 2 * (K ^ 3 / 24 / D) := by ring
  obtain ⟨u0, v0⟩ := abs_le.mp b0
  obtain ⟨u1, v1⟩ := abs_le.mp b1
  rw [e, esplit, abs_le]
  constructor <;> linarith

theorem tendsto_sq_mul_sub {K R : ℝ} (hK : 0 ≤ K) (hR : 1 ≤ R) :
    Tendsto (fun d : ℕ => (d : ℝ) ^ 2 *
      (2 * sin (K / (2 * (R * d + 1))) - 2 * sin (K / (2 * (R * d))))) atTop
      (𝓝 (-(K / R ^ 2))) := by
  apply tendsto_of_abs_sub_le (C := K + K ^ 3 / 12)
  filter_upwards [eventually_ge_atTop 1] with d hd
  rw [sub_neg_eq_add]
  exact abs_sq_mul_sub_le hK hR (by exact_mod_cast hd)

/-- Jordan's inequality gives a lower bound on the frequencies:
`(T/R) j ≤ Td · ω(Rd + 1, j)` for `j < Rd`. -/
theorem le_mul_freq {R T d j : ℕ} (hR : 1 ≤ R) (hd : 1 ≤ d) (hjr : j < R * d) :
    (T / R : ℝ) * j ≤ ((T * d : ℕ) : ℝ) * freq (R * d + 1) j := by
  unfold freq
  push_cast
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hjr' : (j:ℝ) < R * d := by exact_mod_cast hjr
  have hRd : (1:ℝ) ≤ R * d := by nlinarith
  have hx0 : (0:ℝ) ≤ j / (R * d + 1) := by positivity
  have hx1 : (j:ℝ) / (R * d + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hs := le_sin_mul hx0 hx1
  have e : π / 2 * ((j:ℝ) / (R * d + 1)) = π * j / (2 * (R * d + 1)) := by field
  rw [e] at hs
  have h1 : (T:ℝ) * d * (2 * ((j:ℝ) / (R * d + 1))) ≤
      T * d * (2 * sin (π * j / (2 * (R * d + 1)))) := by gcongr
  have h2 : (T / R : ℝ) * j ≤ T * d * (2 * ((j:ℝ) / (R * d + 1))) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have e2 : (T:ℝ) * d * (2 * ((j:ℝ) / (R * d + 1))) * R = T * j * (2 * R * d / (R * d + 1)) := by
      field
    rw [e2]
    have h3 : 1 ≤ 2 * (R:ℝ) * d / (R * d + 1) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    exact le_mul_of_one_le_right (by positivity) h3
  linarith

/-- `d² (ω(Rd, j) - ω(Rd + 1, j)) ≤ π j/R²`. -/
theorem sq_mul_freq_sub_le {R d j : ℕ} (hR : 1 ≤ R) (hd : 1 ≤ d) :
    (d:ℝ) ^ 2 * (freq (R * d) j - freq (R * d + 1) j) ≤ π * j / R ^ 2 := by
  unfold freq
  push_cast
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hR0 : (0:ℝ) < R := by linarith
  have hd0 : (0:ℝ) < d := by linarith
  have hs := abs_sin_sub_sin_le (π * j / (2 * (R * d))) (π * j / (2 * (R * d + 1)))
  have hs' := (abs_le.mp hs).2
  have e : π * (j:ℝ) / (2 * (R * d)) - π * j / (2 * (R * d + 1)) =
      π * j / (2 * (R * d * (R * d + 1))) := by
    field
  rw [e, abs_of_nonneg (by positivity)] at hs'
  calc (d:ℝ) ^ 2 * (2 * sin (π * j / (2 * (R * d))) - 2 * sin (π * j / (2 * (R * d + 1))))
      = 2 * (d:ℝ) ^ 2 * (sin (π * j / (2 * (R * d))) - sin (π * j / (2 * (R * d + 1)))) := by
        ring
    _ ≤ 2 * (d:ℝ) ^ 2 * (π * j / (2 * (R * d * (R * d + 1)))) := by gcongr
    _ = π * j / R ^ 2 * (R * d / (R * d + 1)) := by field
    _ ≤ π * j / R ^ 2 * 1 := by
        gcongr
        rw [div_le_one (by positivity)]
        linarith
    _ = π * j / R ^ 2 := mul_one _

/-- The top frequency of a string with `n + 1` links is at least `1`. -/
theorem one_le_freq_top {n : ℕ} (hn : 1 ≤ n) : 1 ≤ freq (n + 1) n := by
  unfold freq
  push_cast
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : (0:ℝ) ≤ n / (n + 1) := by positivity
  have hx1 : (n:ℝ) / (n + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hs := le_sin_mul hx0 hx1
  have e : π / 2 * ((n:ℝ) / (n + 1)) = π * n / (2 * (n + 1)) := by field
  rw [e] at hs
  have h2 : (1:ℝ) / 2 ≤ n / (n + 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  linarith

/-- `|log(1 - e^{-2u})| ≤ 2 e^{-2u}` for `u ≥ 1/2`. -/
theorem abs_thermal_le {u : ℝ} (hu : 1 / 2 ≤ u) : |thermal u| ≤ 2 * exp (-2 * u) := by
  have hx0 : 0 < exp (-2 * u) := exp_pos _
  have he : exp (-2 * u) * exp (2 * u) = 1 := by
    rw [← exp_add, show -2 * u + 2 * u = 0 by ring, exp_zero]
  have h2 : 2 ≤ exp (2 * u) := by linarith [add_one_le_exp (2 * u)]
  have hx : exp (-2 * u) ≤ 1 / 2 := by nlinarith
  have hpos : 0 < 1 - exp (-2 * u) := by linarith
  have hlog := one_sub_inv_le_log_of_pos hpos
  have hle : log (1 - exp (-2 * u)) ≤ 0 := log_nonpos hpos.le (by linarith)
  have hinv : (1 - exp (-2 * u))⁻¹ ≤ 1 + 2 * exp (-2 * u) := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith
  unfold thermal
  rw [abs_of_nonpos hle]
  linarith

/-! ## Decomposition into modes -/

theorem thermalDiff_eq {R T d : ℕ} (h : 1 ≤ R * d) :
    thermalDiff R T d = ∑ j ∈ Ico 1 (R * d), mixed R T d j + edge R T d := by
  unfold thermalDiff thermalSum mixed edge
  rw [sum_Ico_succ_top h, sum_Ico_succ_top h]
  simp only [sum_add_distrib, sum_sub_distrib]
  ring

/-- The mean value theorem twice: the contribution of mode `j` is
`thermalKernel u · (ω(Rd + 1, j) - ω(Rd, j))` with `u` between `Td ω(Rd + 1, j)` and
`(Td + 1) ω(Rd, j)`. -/
theorem mixed_eq {R T d j : ℕ} (hT : 1 ≤ T) (hd : 1 ≤ d) (hj : 1 ≤ j) (hjr : j < R * d) :
    ∃ u : ℝ, ((T * d : ℕ) : ℝ) * freq (R * d + 1) j < u ∧
      u < (((T * d : ℕ) : ℝ) + 1) * freq (R * d) j ∧
      mixed R T d j = thermalKernel u * (freq (R * d + 1) j - freq (R * d) j) := by
  have ha : 0 < freq (R * d + 1) j := freq_pos hj (by omega)
  have hab : freq (R * d + 1) j < freq (R * d) j := freq_succ_lt hj hjr.le
  have hs : (0 : ℝ) < ((T * d : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hT hd)
  obtain ⟨w, hw, u, hu, h⟩ := mixed_mvt ha hab hs
  refine ⟨u, (mul_lt_mul_of_pos_left hw.1 hs).trans hu.1,
    hu.2.trans (mul_lt_mul_of_pos_left hw.2 (by positivity)), ?_⟩
  unfold mixed
  rw [Nat.cast_add_one]
  exact h

/-- Uniform domination of the contribution of mode `j`, summable in `j`. -/
theorem abs_sq_mixed_le {R T d j : ℕ} (hR : 1 ≤ R) (hT : 1 ≤ T) (hd : 1 ≤ d) (hj : 1 ≤ j)
    (hjr : j < R * d) :
    |(d : ℝ) ^ 2 * mixed R T d j| ≤
      kernelConst (1 / R) * π / R ^ 2 * ((j : ℝ) ^ 1 * exp (-(T / R : ℝ) * j)) := by
  obtain ⟨u, hu1, -, h⟩ := mixed_eq hT hd hj hjr
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < R := by linarith
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hlow := le_mul_freq (T := T) hR hd hjr
  have hTj : 1 / (R : ℝ) ≤ (T / R : ℝ) * j := by
    rw [div_mul_eq_mul_div]
    exact (div_le_div_iff_of_pos_right hR0).mpr (by nlinarith)
  have hu : (T / R : ℝ) * j ≤ u := by linarith
  have hK := abs_thermalKernel_le (u₀ := 1 / (R : ℝ)) (by positivity) (hTj.trans hu)
  have hexp : exp (-u) ≤ exp (-(T / R : ℝ) * j) := exp_le_exp.mpr (by linarith)
  have hC := kernelConst_nonneg (u₀ := 1 / (R : ℝ)) (by positivity)
  have hab := freq_succ_lt hj hjr.le
  have hsq := sq_mul_freq_sub_le (j := j) hR hd
  rw [h]
  have e : |(d : ℝ) ^ 2 * (thermalKernel u * (freq (R * d + 1) j - freq (R * d) j))| =
      |thermalKernel u| * ((d : ℝ) ^ 2 * (freq (R * d) j - freq (R * d + 1) j)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (d : ℝ) ^ 2),
      abs_of_neg (by linarith : freq (R * d + 1) j - freq (R * d) j < 0)]
    ring
  rw [e]
  calc |thermalKernel u| * ((d : ℝ) ^ 2 * (freq (R * d) j - freq (R * d + 1) j))
      ≤ (kernelConst (1 / R) * exp (-(T / R : ℝ) * j)) * (π * j / R ^ 2) :=
        mul_le_mul (hK.trans (mul_le_mul_of_nonneg_left hexp hC)) hsq
          (mul_nonneg (by positivity) (by linarith)) (mul_nonneg hC (exp_pos _).le)
    _ = kernelConst (1 / R) * π / R ^ 2 * ((j : ℝ) ^ 1 * exp (-(T / R : ℝ) * j)) := by ring

/-- The top mode is exponentially small: `|edge R T d| ≤ 4 e^{-d}`. -/
theorem abs_edge_le {R T d : ℕ} (hR : 1 ≤ R) (hT : 1 ≤ T) (hd : 1 ≤ d) :
    |edge R T d| ≤ 4 * exp (-(d : ℝ)) := by
  have hω := one_le_freq_top (n := R * d) (by nlinarith)
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : (d : ℝ) ≤ ((T * d : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have hsω : ((T * d : ℕ) : ℝ) * 1 ≤ ((T * d : ℕ) : ℝ) * freq (R * d + 1) (R * d) :=
    mul_le_mul_of_nonneg_left hω (by positivity)
  have h1 : (1:ℝ) / 2 ≤ ((T * d : ℕ) : ℝ) * freq (R * d + 1) (R * d) := by linarith
  have h2 : (1:ℝ) / 2 ≤ (((T * d : ℕ) : ℝ) + 1) * freq (R * d + 1) (R * d) := by linarith
  have e1 := abs_le.mp (abs_thermal_le h1)
  have e2 := abs_le.mp (abs_thermal_le h2)
  have x1 : exp (-2 * (((T * d : ℕ) : ℝ) * freq (R * d + 1) (R * d))) ≤ exp (-(d:ℝ)) :=
    exp_le_exp.mpr (by linarith)
  have x2 : exp (-2 * ((((T * d : ℕ) : ℝ) + 1) * freq (R * d + 1) (R * d))) ≤ exp (-(d:ℝ)) :=
    exp_le_exp.mpr (by linarith)
  unfold edge
  rw [Nat.cast_add_one, abs_le]
  obtain ⟨a1, a2⟩ := e1
  obtain ⟨b1, b2⟩ := e2
  constructor <;> linarith

theorem tendsto_sq_edge {R T : ℕ} (hR : 1 ≤ R) (hT : 1 ≤ T) :
    Tendsto (fun d : ℕ => (d : ℝ) ^ 2 * edge R T d) atTop (𝓝 0) := by
  have h0 : Tendsto (fun d : ℕ => (d : ℝ) ^ 2 * exp (-(d : ℝ))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp tendsto_natCast_atTop_atTop
  have h4 := h0.const_mul 4
  rw [mul_zero] at h4
  refine squeeze_zero_norm' ?_ h4
  filter_upwards [eventually_ge_atTop 1] with d hd
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (d:ℝ) ^ 2)]
  calc (d:ℝ) ^ 2 * |edge R T d| ≤ (d:ℝ) ^ 2 * (4 * exp (-(d:ℝ))) :=
        mul_le_mul_of_nonneg_left (abs_edge_le hR hT hd) (by positivity)
    _ = 4 * ((d:ℝ) ^ 2 * exp (-(d:ℝ))) := by ring

/-! ## The continuum limit `d → ∞` at fixed `T` -/

/-- Pointwise limit of the contribution of mode `j`. -/
theorem tendsto_sq_mixed {R T j : ℕ} (hR : 1 ≤ R) (hT : 1 ≤ T) (hj : 1 ≤ j) :
    Tendsto (fun d : ℕ => (d : ℝ) ^ 2 * mixed R T d j) atTop (𝓝 (thermalTerm R T j)) := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hK : (0 : ℝ) ≤ π * j := by positivity
  have hex : ∀ d : ℕ, ∃ u : ℝ, j < d → (((T * d : ℕ) : ℝ) * freq (R * d + 1) j < u ∧
      u < (((T * d : ℕ) : ℝ) + 1) * freq (R * d) j ∧
      mixed R T d j = thermalKernel u * (freq (R * d + 1) j - freq (R * d) j)) := by
    intro d
    by_cases hd : j < d
    · obtain ⟨u, hu⟩ := mixed_eq (R := R) (d := d) hT (by omega) hj (by nlinarith)
      exact ⟨u, fun _ => hu⟩
    · exact ⟨0, fun h => absurd h hd⟩
  choose u hu using hex
  have hL : Tendsto (fun d : ℕ => ((T * d : ℕ) : ℝ) * freq (R * d + 1) j) atTop
      (𝓝 ((T : ℝ) * (π * j / R))) := by
    refine ((tendsto_mul_two_sin hK hR' zero_le_one).const_mul (T : ℝ)).congr fun d => ?_
    unfold freq
    push_cast
    ring
  have hF := tendsto_mul_two_sin hK hR' le_rfl
  simp only [add_zero] at hF
  have hU : Tendsto (fun d : ℕ => (((T * d : ℕ) : ℝ) + 1) * freq (R * d) j) atTop
      (𝓝 ((T : ℝ) * (π * j / R))) := by
    have h2 := (hF.const_mul (T : ℝ)).add (hF.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    unfold freq
    push_cast
    field
  have hu_lim : Tendsto u atTop (𝓝 ((T : ℝ) * (π * j / R))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
    · filter_upwards [eventually_gt_atTop j] with d hd
      exact (hu d hd).1.le
    · filter_upwards [eventually_gt_atTop j] with d hd
      exact (hu d hd).2.1.le
  have hpos : 0 < (T : ℝ) * (π * j / R) := by positivity
  have hKu : Tendsto (fun d => thermalKernel (u d)) atTop
      (𝓝 (thermalKernel ((T : ℝ) * (π * j / R)))) :=
    (continuousAt_thermalKernel hpos).tendsto.comp hu_lim
  have hB := tendsto_sq_mul_sub hK hR'
  have hlim : thermalTerm R T j =
      thermalKernel ((T : ℝ) * (π * j / R)) * (-(π * j / R ^ 2)) := by
    unfold thermalTerm
    ring
  rw [hlim]
  refine (hKu.mul hB).congr' ?_
  filter_upwards [eventually_gt_atTop j] with d hd
  rw [(hu d hd).2.2]
  unfold freq
  push_cast
  ring

/-- The excited-state sum over `1 ≤ j < Rd` converges, by dominated convergence. -/
theorem tendsto_sq_mainSum {R T : ℕ} (hR : 1 ≤ R) (hT : 1 ≤ T) :
    Tendsto (fun d : ℕ => ∑ j ∈ Ico 1 (R * d), (d : ℝ) ^ 2 * mixed R T d j) atTop
      (𝓝 (thermalLimit R T)) := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hr : (0 : ℝ) < (T / R : ℝ) := by positivity
  have hsum : Summable fun j : ℕ =>
      kernelConst (1 / R) * π / R ^ 2 * ((j : ℝ) ^ 1 * exp (-(T / R : ℝ) * j)) :=
    (Real.summable_pow_mul_exp_neg_nat_mul 1 hr).mul_left _
  have hC := kernelConst_nonneg (u₀ := 1 / (R : ℝ)) (by positivity)
  have hlim : ∀ j : ℕ, Tendsto (fun d => mainTerm R T d j) atTop (𝓝 (thermalTerm R T j)) := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have h0 : thermalTerm R T 0 = 0 := by simp [thermalTerm]
      rw [h0]
      refine tendsto_const_nhds.congr fun d => ?_
      rw [mainTerm, ite_eq_right (by simp)]
    · refine (tendsto_sq_mixed hR hT hj).congr' ?_
      filter_upwards [eventually_gt_atTop j] with d hd
      have hmem : j ∈ Ico 1 (R * d) := mem_Ico.mpr ⟨hj, by nlinarith⟩
      rw [mainTerm, ite_eq_left hmem]
  have hbound : ∀ᶠ d in atTop, ∀ j, ‖mainTerm R T d j‖ ≤
      kernelConst (1 / R) * π / R ^ 2 * ((j : ℝ) ^ 1 * exp (-(T / R : ℝ) * j)) := by
    refine Eventually.of_forall fun d j => ?_
    rw [Real.norm_eq_abs]
    by_cases hmem : j ∈ Ico 1 (R * d)
    · rw [mainTerm, ite_eq_left hmem]
      have hj := (mem_Ico.mp hmem).1
      have hjr := (mem_Ico.mp hmem).2
      have hd : 1 ≤ d := by
        rcases Nat.eq_zero_or_pos d with rfl | h
        · simp at hjr
        · exact h
      exact abs_sq_mixed_le hR hT hd hj hjr
    · rw [mainTerm, ite_eq_right hmem, abs_zero]
      exact mul_nonneg (div_nonneg (mul_nonneg hC pi_pos.le) (by positivity)) (by positivity)
  have hfin : ∀ d : ℕ, ∑' j, mainTerm R T d j = ∑ j ∈ Ico 1 (R * d), (d : ℝ) ^ 2 * mixed R T d j := by
    intro d
    rw [tsum_eq_sum (s := Ico 1 (R * d))]
    · exact sum_congr rfl fun j hj => by rw [mainTerm, ite_eq_left hj]
    · intro j hj
      rw [mainTerm, ite_eq_right hj]
  exact (tendsto_tsum_of_dominated_convergence hsum hlim hbound).congr hfin

/-- **Continuum limit of the excited states.** For `R, T ≥ 1`,
`d² · thermalDiff R T d → thermalLimit R T` as `d → ∞`. -/
theorem tendsto_thermalDiff {R T : ℕ} (hR : 1 ≤ R) (hT : 1 ≤ T) :
    Tendsto (fun d : ℕ => (d : ℝ) ^ 2 * thermalDiff R T d) atTop (𝓝 (thermalLimit R T)) := by
  have h := (tendsto_sq_mainSum hR hT).add (tendsto_sq_edge hR hT)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  rw [thermalDiff_eq (R := R) (T := T) (d := d) (by nlinarith), mul_add, mul_sum]

/-! ## The limit `T → ∞` -/

theorem exp_neg_le_inv {y : ℝ} (hy : 0 < y) : exp (-y) ≤ 1 / y := by
  rw [exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le hy (by linarith [add_one_le_exp y])

theorem abs_thermalTerm_le {R T j : ℕ} (hR : 1 ≤ R) (hT : 1 ≤ T) (hj : 1 ≤ j) :
    |thermalTerm R T j| ≤ π * j / R ^ 2 * (kernelConst (π / R) * exp (-(T * (π * j / R)))) := by
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hT' : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hu : π / R ≤ (T:ℝ) * (π * j / R) := by
    have e : (T:ℝ) * (π * j / R) = (T * j) * (π / R) := by ring
    rw [e]
    exact le_mul_of_one_le_left (by positivity) (by nlinarith)
  unfold thermalTerm
  rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0:ℝ) ≤ π * j / R ^ 2)]
  exact mul_le_mul_of_nonneg_left (abs_thermalKernel_le (by positivity) hu) (by positivity)

/-- Summable domination of the limit terms, uniform in `T ≥ 1`. -/
theorem norm_thermalTerm_le {R T : ℕ} (hR : 1 ≤ R) (hT : 1 ≤ T) (j : ℕ) :
    ‖thermalTerm R T j‖ ≤
      π / R ^ 2 * kernelConst (π / R) * ((j : ℝ) ^ 1 * exp (-(π / R : ℝ) * j)) := by
  rw [Real.norm_eq_abs]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [thermalTerm]
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hT' : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hC := kernelConst_nonneg (u₀ := π / (R:ℝ)) (by positivity)
  have hle : (π / R : ℝ) * j ≤ T * (π * j / R) := by
    have e : (T:ℝ) * (π * j / R) = T * ((π / R) * j) := by ring
    rw [e]
    exact le_mul_of_one_le_left (by positivity) hT'
  have hexp : exp (-(T * (π * j / R))) ≤ exp (-(π / R : ℝ) * j) :=
    exp_le_exp.mpr (by linarith)
  calc |thermalTerm R T j| ≤ π * j / R ^ 2 * (kernelConst (π / R) * exp (-(T * (π * j / R)))) :=
        abs_thermalTerm_le hR hT hj
    _ ≤ π * j / R ^ 2 * (kernelConst (π / R) * exp (-(π / R : ℝ) * j)) := by gcongr
    _ = π / R ^ 2 * kernelConst (π / R) * ((j : ℝ) ^ 1 * exp (-(π / R : ℝ) * j)) := by ring

/-- Decay in `T`, uniform in `j`: `|thermalTerm R T j| ≤ K(π/R)/(R T)`. -/
theorem abs_thermalTerm_le_div {R T j : ℕ} (hR : 1 ≤ R) (hT : 1 ≤ T) :
    |thermalTerm R T j| ≤ kernelConst (π / R) / R / T := by
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hT0 : (0:ℝ) < T := by exact_mod_cast hT
  have hC := kernelConst_nonneg (u₀ := π / (R:ℝ)) (by positivity)
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [thermalTerm, Nat.cast_zero, mul_zero, zero_div, neg_zero, zero_mul, abs_zero]
    positivity
  have hj0 : (0:ℝ) < j := by exact_mod_cast hj
  have hy : 0 < (T:ℝ) * (π * j / R) := by positivity
  calc |thermalTerm R T j| ≤ π * j / R ^ 2 * (kernelConst (π / R) * exp (-(T * (π * j / R)))) :=
        abs_thermalTerm_le hR hT hj
    _ ≤ π * j / R ^ 2 * (kernelConst (π / R) * (1 / (T * (π * j / R)))) := by
        gcongr
        exact exp_neg_le_inv hy
    _ = kernelConst (π / R) / R / T := by field

theorem summable_thermalTerm {R T : ℕ} (hR : 1 ≤ R) (hT : 1 ≤ T) :
    Summable (thermalTerm R T) := by
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  exact Summable.of_norm_bounded
    ((Real.summable_pow_mul_exp_neg_nat_mul 1 (by positivity : (0:ℝ) < π / R)).mul_left _)
    (norm_thermalTerm_le hR hT)

/-- **The excited states disappear at large time extent.** `thermalLimit R T → 0` as `T → ∞`. -/
theorem tendsto_thermalLimit {R : ℕ} (hR : 1 ≤ R) :
    Tendsto (fun T : ℕ => thermalLimit R T) atTop (𝓝 0) := by
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hsum : Summable fun j : ℕ =>
      π / R ^ 2 * kernelConst (π / R) * ((j : ℝ) ^ 1 * exp (-(π / R : ℝ) * j)) :=
    (Real.summable_pow_mul_exp_neg_nat_mul 1 (by positivity : (0:ℝ) < π / R)).mul_left _
  have hlim : ∀ j : ℕ, Tendsto (fun T : ℕ => thermalTerm R T j) atTop (𝓝 0) := by
    intro j
    apply tendsto_of_abs_sub_le (C := kernelConst (π / R) / R)
    filter_upwards [eventually_ge_atTop 1] with T hT
    rw [sub_zero]
    exact abs_thermalTerm_le_div hR hT
  have hbound : ∀ᶠ T in atTop, ∀ j, ‖thermalTerm R T j‖ ≤
      π / R ^ 2 * kernelConst (π / R) * ((j : ℝ) ^ 1 * exp (-(π / R : ℝ) * j)) := by
    filter_upwards [eventually_ge_atTop 1] with T hT j
    exact norm_thermalTerm_le hR hT j
  have h := tendsto_tsum_of_dominated_convergence hsum hlim hbound
  rw [tsum_zero] at h
  exact h

/-- At finite `T` the excited states strictly raise the force: `thermalLimit R T > 0`. -/
theorem thermalLimit_pos {R T : ℕ} (hR : 1 ≤ R) (hT : 1 ≤ T) : 0 < thermalLimit R T := by
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hT0 : (0:ℝ) < T := by exact_mod_cast hT
  have hterm : ∀ j : ℕ, 1 ≤ j → 0 < thermalTerm R T j := by
    intro j hj
    have hj0 : (0:ℝ) < j := by exact_mod_cast hj
    have hk := thermalKernel_neg (u := (T:ℝ) * (π * j / R)) (by positivity)
    unfold thermalTerm
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (by positivity)) hk
  have hnn : ∀ j : ℕ, 0 ≤ thermalTerm R T j := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [thermalTerm]
    · exact (hterm j hj).le
  exact (summable_thermalTerm hR hT).tsum_pos hnn 1 (hterm 1 le_rfl)

end
end Theory.GaussianString
