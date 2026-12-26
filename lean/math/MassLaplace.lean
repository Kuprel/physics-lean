import Mathlib
import math.Irreducible

/-!
# Reading the lower mass edge from positive Laplace data

Only integer times 1,2,… are used. The spectral measure may have
infinite total mass. Finiteness of the positive-time transforms is
required explicitly because the Bochner integral defaults to zero
outside its domain. The lower-edge test works even on arbitrarily
sparse unbounded sequences of times.
-/
namespace Theory.MassLaplace
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Set Topology

def weight (m : ℝ) (n : ℕ) (x : ℝ) := Real.exp ((m-x)*(n+1:ℝ))

def regular (μ : Measure ℝ) : Prop := ∀ n, Integrable (weight 0 n) μ

def value (μ : Measure ℝ) (m : ℝ) (n : ℕ) := ∫ x, weight m n x ∂μ

variable {μ : Measure ℝ} {m η C : ℝ}

theorem nonneg (μ : Measure ℝ) (m : ℝ) (n : ℕ) : 0 ≤ value μ m n :=
  integral_nonneg fun _ => (Real.exp_pos _).le

theorem shift (μ : Measure ℝ) (m η : ℝ) (n : ℕ) :
    value μ (m+η) n = Real.exp (η*(n+1:ℝ)) * value μ m n := by
  unfold value
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [weight,weight,← Real.exp_add]
  congr 1
  ring

theorem regular.integrable (h : regular μ) (m : ℝ) (n : ℕ) : Integrable (weight m n) μ := by
  refine ((h n).const_mul (Real.exp (m*(n+1:ℝ)))).congr ?_
  filter_upwards with x
  simp only [weight,← Real.exp_add]
  congr 1
  ring

theorem regular.restrict (h : regular μ) (s : Set ℝ) : regular (μ.restrict s) :=
  fun n => (h n).restrict

theorem supported : μ (Iio m) = 0 ↔ ∀ᵐ x ∂μ, m ≤ x := by
  rw [ae_iff]
  simp only [not_le,Iio]

theorem dominated {x : ℝ} (h : m ≤ x) (n : ℕ) : weight m n x ≤ weight m 0 x := by
  simp only [weight,Real.exp_le_exp,Nat.cast_zero,zero_add,mul_one]
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (Nat.cast_nonneg (α := ℝ) n)]

theorem bound (h : regular μ) (s : μ (Iio m) = 0) (n : ℕ) :
    value μ m n ≤ value μ m 0 :=
  integral_mono_ae (h.integrable m n) (h.integrable m 0)
    ((supported.mp s).mono fun _ hx => dominated hx n)

/-- A strictly positive lower-tail witness would grow at least linearly. -/
def tail (m x : ℝ) := max (m-x) 0 * Real.exp (m-x)

theorem tail_nonneg (m x : ℝ) : 0 ≤ tail m x := by unfold tail; positivity

theorem tail_le (m x : ℝ) (n : ℕ) : (n:ℝ) * tail m x ≤ weight m n x := by
  rcases le_total m x with h|h
  · rw [tail,max_eq_right (sub_nonpos.mpr h),zero_mul,mul_zero]
    exact (Real.exp_pos _).le
  rw [tail,max_eq_left (sub_nonneg.mpr h),← mul_assoc,weight,
    show (m-x)*(n+1:ℝ) = n*(m-x)+(m-x) by ring,Real.exp_add]
  exact mul_le_mul_of_nonneg_right
    (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)) (Real.exp_pos _).le

theorem support_of_frequent (h : regular μ) (b : ∃ᶠ n in atTop, value μ m n ≤ C) :
    μ (Iio m) = 0 := by
  have ht : Integrable (tail m) μ := by
    apply (h.integrable m 1).mono' (by unfold tail; fun_prop)
    filter_upwards with x
    rw [Real.norm_of_nonneg (tail_nonneg m x)]
    simpa using tail_le m x 1
  have hz : (∫ x, tail m x ∂μ) = 0 := by
    apply le_antisymm _ (integral_nonneg (tail_nonneg m))
    by_contra! p
    have grow := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const p
    obtain ⟨n,hn,gt⟩ := (b.and_eventually (grow.eventually (eventually_gt_atTop C))).exists
    apply gt.not_ge
    rw [← integral_const_mul]
    exact le_trans (integral_mono (ht.const_mul _) (h.integrable m n) (fun x =>
      tail_le m x n)) hn
  apply supported.mpr
  filter_upwards [(integral_eq_zero_iff_of_nonneg (tail_nonneg m) ht).mp hz] with x hx
  change tail m x = 0 at hx
  by_contra! hlt
  exact (mul_pos (lt_of_lt_of_le (sub_pos.mpr hlt) (le_max_left _ _))
    (Real.exp_pos (m-x))).ne' hx

theorem edge_iff (h : regular μ) :
    μ (Iio m) = 0 ↔ ∃ C, ∃ᶠ n in atTop, value μ m n ≤ C :=
  ⟨fun s => ⟨_,(Eventually.of_forall (bound h s)).frequently⟩,
    fun ⟨_,b⟩ => support_of_frequent h b⟩

theorem decay (h : η < 0) :
    Tendsto (fun n : ℕ => Real.exp (η*(n+1:ℝ))) atTop (𝓝 0) := by
  have r : Tendsto (fun n : ℕ => (n+1:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  exact Real.tendsto_exp_atBot.comp (r.const_mul_atTop_of_neg h)

/-- A continuous spectrum at threshold contributes no constant term. -/
theorem residue (h : regular μ) (s : μ (Iio m) = 0) :
    Tendsto (value μ m) atTop (𝓝 (μ.real {m})) := by
  have e : (∫ x, ({m} : Set ℝ).indicator (fun _ => (1:ℝ)) x ∂μ) = μ.real {m} := by
    rw [integral_indicator (measurableSet_singleton m),integral_singleton,smul_eq_mul,mul_one]
  rw [← e]
  refine tendsto_integral_of_dominated_convergence (F := weight m) (weight m 0)
    (fun n => (h.integrable m n).aestronglyMeasurable) (h.integrable m 0) ?_ ?_
  · intro n
    filter_upwards [supported.mp s] with x hx
    rw [Real.norm_of_nonneg (show 0 ≤ weight m n x from (Real.exp_pos _).le)]
    exact dominated hx n
  filter_upwards [supported.mp s] with x hx
  rcases hx.eq_or_lt with rfl|hlt
  · simp [weight]
  rw [indicator_of_notMem (show x ∉ ({m}:Set ℝ) from hlt.ne')]
  exact decay (sub_neg.mpr hlt)

end
end Theory.MassLaplace
