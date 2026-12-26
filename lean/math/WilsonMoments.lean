import Mathlib
import math.Irreducible

/-!
# A mass gap test on three successive correlations

For a positive moment sequence s(n) = ∫ qⁿ dμ, with 0 ≤ q ≤ 1, the
successive drops halve at arbitrarily late indices iff q avoids (1/2,1)
almost everywhere. The endpoint 1 may carry any stationary contribution.
An explicit integral penalty is bounded by just one successful test.
The middle section realizes this test using a probability distribution of
real time shifts or using the Laplace transform of a positive energy law.
Finally the criterion passes from a full-support continuous phase average
to every phase, including those of measure zero.
-/

set_option autoImplicit false

namespace Theory.WilsonMoments
open MeasureTheory Filter Set Topology
noncomputable section

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {q : X → ℝ}

/-- The successive drops are required to halve at arbitrarily large
indices. A constant vacuum contribution cancels exactly. -/
def Halves (s : ℕ → ℝ) : Prop :=
  ∃ᶠ n in atTop, 2 * (s (n+1) - s (n+2)) ≤ s n - s (n+1)

def sample (μ : Measure X) (q : X → ℝ) (n : ℕ) : ℝ := ∫ x, q x ^ n ∂μ

def residual (μ : Measure X) (q : X → ℝ) (n : ℕ) : ℝ :=
  ∫ x, (2*q x)^n * (1-q x) ∂μ

theorem sample_integrable (m : Measurable q) (a : ∀ᵐ x ∂μ, q x ∈ Icc (0:ℝ) 1) (n : ℕ) :
    Integrable (fun x => q x ^ n) μ := by
  apply Integrable.of_bound (by fun_prop) 1
  filter_upwards [a] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hx.1 n)]
  exact pow_le_one₀ hx.1 hx.2

theorem residual_integrable (m : Measurable q) (a : ∀ᵐ x ∂μ, q x ∈ Icc (0:ℝ) 1) (n : ℕ) :
    Integrable (fun x => (2*q x)^n * (1-q x)) μ := by
  apply Integrable.of_bound (by fun_prop) (2^n)
  filter_upwards [a] with x hx
  rcases hx with ⟨l,u⟩
  have b := pow_le_pow_left₀ (show 0 ≤ 2*q x by positivity) (show 2*q x ≤ 2 by linarith) n
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr u))]
  exact (mul_le_of_le_one_right (by positivity) (by linarith)).trans b

theorem residual_eq (m : Measurable q) (a : ∀ᵐ x ∂μ, q x ∈ Icc (0:ℝ) 1) (n : ℕ) :
    residual μ q n = 2^n * (sample μ q n - sample μ q (n+1)) := by
  rw [residual,sample,sample,← integral_sub (sample_integrable m a _) (sample_integrable m a _),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_pow,pow_succ]
  ring

theorem residual_step (m : Measurable q) (a : ∀ᵐ x ∂μ, q x ∈ Icc (0:ℝ) 1) (n : ℕ) :
    residual μ q (n+1) ≤ residual μ q n ↔
      2*(sample μ q (n+1) - sample μ q (n+2)) ≤ sample μ q n - sample μ q (n+1) := by
  rw [residual_eq m a,residual_eq m a,pow_succ,mul_assoc]
  exact mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 2^n)

/-- Discrete convexity propagates information at late separations all
the way back to the first sample. -/
theorem residual_convex (m : Measurable q) (a : ∀ᵐ x ∂μ, q x ∈ Icc (0:ℝ) 1) :
    Monotone fun n => residual μ q (n+1) - residual μ q n := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [residual]
  rw [← integral_sub (residual_integrable m a _) (residual_integrable m a _),
    ← integral_sub (residual_integrable m a _) (residual_integrable m a _)]
  apply integral_mono_ae ((residual_integrable m a _).sub (residual_integrable m a _))
    ((residual_integrable m a _).sub (residual_integrable m a _))
  filter_upwards [a] with x hx
  have l := mul_nonneg (pow_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hx.1) n)
    (mul_nonneg (sub_nonneg.mpr hx.2) (sq_nonneg (2*q x-1)))
  simp only [Pi.sub_apply]
  rw [pow_succ _ (n+1),pow_succ _ n]
  linarith only [l]

theorem residual_decreasing (m : Measurable q) (a : ∀ᵐ x ∂μ, q x ∈ Icc (0:ℝ) 1)
    (s : Halves (sample μ q)) : Antitone (residual μ q) := by
  apply antitone_nat_of_succ_le
  intro n
  obtain ⟨k,hk,b⟩ := frequently_atTop.mp s n
  exact sub_nonpos.mp ((residual_convex m a hk).trans
    (sub_nonpos.mpr ((residual_step m a k).mpr b)))

/-- A quantitative penalty for spectral weight strictly between the
cut and the stationary mode. It vanishes at both endpoints. -/
def penalty (q : X → ℝ) (x : X) := max (2*q x - 1) 0 * (1-q x)

theorem integrable_penalty (m : Measurable q) (a : ∀ᵐ x ∂μ, q x ∈ Icc (0:ℝ) 1) :
    Integrable (penalty q) μ := by
  apply Integrable.of_bound (by unfold penalty; fun_prop) 1
  filter_upwards [a] with x hx
  rcases hx with ⟨l,u⟩
  unfold penalty
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (le_max_right _ _) (sub_nonneg.mpr u))]
  exact (mul_le_of_le_one_right (le_max_right _ _) (by linarith)).trans
    (max_le (by linarith) zero_le_one)

theorem penalty_le (m : Measurable q) (a : ∀ᵐ x ∂μ, q x ∈ Icc (0:ℝ) 1) (n : ℕ) :
    n * (∫ x, penalty q x ∂μ) ≤ residual μ q n := by
  rw [residual,← integral_const_mul]
  apply integral_mono_ae ((integrable_penalty m a).const_mul _) (residual_integrable m a n)
  filter_upwards [a] with x hx
  rcases hx with ⟨l,u⟩
  rw [penalty,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr u)
  rcases le_total 0 (2*q x - 1) with h|h
  · rw [max_eq_left h]
    have b := one_add_mul_le_pow (show -2 ≤ 2*q x - 1 by linarith) n
    rw [show 1+(2*q x-1) = 2*q x by ring] at b
    linarith
  rw [max_eq_right h,mul_zero]
  positivity

theorem small_of_bounded (m : Measurable q) (a : ∀ᵐ x ∂μ, q x ∈ Icc (0:ℝ) 1)
    (K : ℝ) (b : ∃ᶠ n in atTop, residual μ q n ≤ K) :
    ∀ᵐ x ∂μ, q x ≤ 1/2 ∨ q x = 1 := by
  have pos : 0 ≤ᵐ[μ] penalty q := by
    filter_upwards [a] with x hx
    exact mul_nonneg (le_max_right _ _) (sub_nonneg.mpr hx.2)
  have hz : ∫ x, penalty q x ∂μ = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae pos)
    by_contra! p
    obtain ⟨n,hn⟩ := exists_nat_gt (K / ∫ x, penalty q x ∂μ)
    obtain ⟨k,hk,bk⟩ := frequently_atTop.mp b n
    have e := (div_lt_iff₀ p).mp (hn.trans_le (Nat.cast_le.mpr hk))
    exact e.not_ge ((penalty_le m a k).trans bk)
  have e := (integral_eq_zero_iff_of_nonneg_ae pos (integrable_penalty m a)).mp hz
  filter_upwards [e] with x hx
  change max (2*q x-1) 0 * (1-q x) = 0 at hx
  rcases mul_eq_zero.mp hx with l|r
  · left
    linarith [show 2*q x - 1 ≤ 0 from (le_max_left _ _).trans_eq l]
  · exact Or.inr (sub_eq_zero.mp r).symm

/-- Three scalar measurements at an index n give an explicit bound on
an integral over the open band (1/2,1). -/
theorem penalty_of_step (m : Measurable q) (a : ∀ᵐ x ∂μ, q x ∈ Icc (0:ℝ) 1)
    (n : ℕ) (step : 2*(sample μ q (n+1) - sample μ q (n+2)) ≤
      sample μ q n - sample μ q (n+1)) :
    (n+1:ℕ) * (∫ x, penalty q x ∂μ) ≤ sample μ q 0 - sample μ q 1 := by
  have d (k : ℕ) (hk : k ≤ n) : residual μ q (k+1) ≤ residual μ q k :=
    sub_nonpos.mp ((residual_convex m a hk).trans
      (sub_nonpos.mpr ((residual_step m a n).mpr step)))
  have z (k : ℕ) (hk : k ≤ n+1) : residual μ q k ≤ residual μ q 0 := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (d k (by omega)).trans (ih (by omega))
  have lo := (penalty_le m a (n+1)).trans (z _ le_rfl)
  simpa only [residual_eq m a 0,pow_zero,one_mul] using lo

theorem halves_iff (m : Measurable q) (a : ∀ᵐ x ∂μ, q x ∈ Icc (0:ℝ) 1) :
    Halves (sample μ q) ↔ ∀ᵐ x ∂μ, q x ≤ 1/2 ∨ q x = 1 := by
  constructor
  · intro h
    exact small_of_bounded m a (residual μ q 0)
      (Eventually.frequently (Eventually.of_forall fun n => residual_decreasing m a h (Nat.zero_le n)))
  · intro b
    apply Eventually.frequently
    apply Eventually.of_forall
    intro n
    apply (residual_step m a n).mp
    apply integral_mono_ae (residual_integrable m a _) (residual_integrable m a _)
    filter_upwards [a,b] with x hx he
    rcases he with l|u
    · apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hx.2)
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg (mul_nonneg (by norm_num) hx.1) n)
        (by linarith)
    · simp [u]

/-- A Laplace or Gaussian correlation scale. Both normalizations put the
half point at the same dimensionless frequency. -/
def weight (u : ℝ) := Real.exp (-(Real.log 2 * u))

theorem half_weight {u : ℝ} : weight u ≤ 1/2 ↔ 1 ≤ u := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have z : (1:ℝ)/2 = Real.exp (-(Real.log 2)) := by
    rw [Real.exp_neg,Real.exp_log (by norm_num),one_div]
  rw [weight,z,Real.exp_le_exp,neg_le_neg_iff]
  have a := mul_le_mul_iff_right₀ (b := 1) (c := u) h
  simpa only [mul_one] using a

theorem unit_weight {u : ℝ} : weight u = 1 ↔ u = 0 := by
  unfold weight
  rw [Real.exp_eq_one_iff,neg_eq_zero,mul_eq_zero]
  exact or_iff_right (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'

theorem compare_weight {τ E : ℝ} (ht : 0 < τ) (he : 0 ≤ E) :
    (weight (τ*E) ≤ 1/2 ∨ weight (τ*E) = 1) ↔ E ∉ Ioo 0 τ⁻¹ := by
  rw [half_weight,unit_weight,mul_eq_zero,or_iff_right ht.ne',← inv_le_iff_one_le_mul₀' ht]
  simp only [mem_Ioo]
  constructor
  · rintro (h|h) ⟨l,u⟩
    · exact u.not_ge h
    · exact l.ne' h
  intro k
  exact or_iff_not_imp_right.mpr fun ne => le_of_not_gt fun l => k ⟨lt_of_le_of_ne he (Ne.symm ne),l⟩

theorem quadratic_weight {u : ℝ} (h : 0 ≤ u) :
    (weight (u^2) ≤ 1/2 ∨ weight (u^2) = 1) ↔ (weight u ≤ 1/2 ∨ weight u = 1) := by
  rw [half_weight,half_weight,unit_weight,unit_weight,sq_eq_zero_iff]
  have b := sq_le_sq₀ zero_le_one h
  rw [one_pow] at b
  rw [b]

theorem weight_range {x : ℝ} (hx : 0 ≤ x) : weight x ∈ Icc (0 : ℝ) 1 :=
  ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (Real.log_pos (by norm_num : (1:ℝ) < 2)).le hx))⟩

variable {E : X → ℝ} {τ : ℝ}

theorem laplace_iff (m : Measurable E) (a : ∀ᵐ x ∂μ, 0 ≤ E x) (ht : 0 < τ) :
    Halves (sample μ fun x => weight (τ*E x)) ↔ μ (E ⁻¹' Ioo 0 τ⁻¹) = 0 := by
  rw [halves_iff (by unfold weight; fun_prop)
    (a.mono fun _ hx => weight_range (mul_nonneg ht.le hx))]
  have z : (∀ᵐ x ∂μ, E x ∉ Ioo 0 τ⁻¹) ↔ μ (E ⁻¹' Ioo 0 τ⁻¹) = 0 := by
    rw [ae_iff]
    simp only [not_not]
    rfl
  exact (eventually_congr (a.mono fun _ hx => compare_weight ht hx)).trans z

theorem gauss_iff (m : Measurable E) (a : ∀ᵐ x ∂μ, 0 ≤ E x) (ht : 0 < τ) :
    Halves (sample μ fun x => weight ((τ*E x)^2)) ↔ μ (E ⁻¹' Ioo 0 τ⁻¹) = 0 := by
  rw [← laplace_iff m a ht,
    halves_iff (by unfold weight; fun_prop) (ae_of_all _ fun _ => weight_range (sq_nonneg _)),
    halves_iff (by unfold weight; fun_prop) (a.mono fun _ hx => weight_range (mul_nonneg ht.le hx))]
  exact eventually_congr (a.mono fun _ hx => quadratic_weight (mul_nonneg ht.le hx))

open ProbabilityTheory
open scoped NNReal

def variance (τ : ℝ) (n : ℕ) : ℝ≥0 :=
  ⟨2 * n * Real.log 2 * τ^2, by
    have p := Real.log_pos (by norm_num : (1:ℝ) < 2)
    positivity⟩

/-- A probability distribution of real time shifts. Its variance is
linear in the index, and zero at the initial sample. -/
def timeLaw (τ : ℝ) (n : ℕ) : Measure ℝ :=
  gaussianReal 0 (variance τ n)

instance (τ : ℝ) (n : ℕ) : IsProbabilityMeasure (timeLaw τ n) := by
  unfold timeLaw
  infer_instance

theorem gaussian_cosine (τ r : ℝ) (n : ℕ) :
    (∫ t, Real.cos (t*r) ∂timeLaw τ n) = weight ((τ*r)^2)^n := by
  have i : Integrable (fun t : ℝ => Complex.exp (((t*r : ℝ) : ℂ) * Complex.I)) (timeLaw τ n) :=
    Integrable.of_bound (by fun_prop) 1
      (ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  have a : charFun (timeLaw τ n) r = (weight ((τ*r)^2)^n : ℝ) := by
    unfold timeLaw weight
    rw [charFun_gaussianReal,← Real.exp_natCast_mul,Complex.ofReal_exp]
    rw [show (variance τ n : ℝ) = 2 * n * Real.log 2 * τ^2 from rfl]
    congr 1
    push_cast
    ring
  have b := congrArg Complex.re a
  rw [Complex.ofReal_re,charFun_apply_real] at b
  have e := integral_re i
  simp only [RCLike.re_to_complex,Complex.exp_ofReal_mul_I_re] at e
  rw [e]
  convert b using 2
  congr 1
  funext t
  rw [Complex.ofReal_mul,mul_comm (t:ℂ)]

/-- Gaussian averages of an ordinary real-time autocorrelation. -/
def average (τ : ℝ) (A : ℝ → ℝ) (n : ℕ) := ∫ t, A t ∂timeLaw τ n

theorem average_eq (ν : Measure ℝ) [IsFiniteMeasure ν] (τ : ℝ) :
    average τ (fun t => (charFun ν t).re) =
      sample ν (fun r => weight ((τ*r)^2)) := by
  have a (t : ℝ) : (charFun ν t).re = ∫ r, Real.cos (t*r) ∂ν := by
    have i : Integrable (fun r : ℝ => Complex.exp (((t*r : ℝ) : ℂ) * Complex.I)) ν :=
      Integrable.of_bound (by fun_prop) 1
        (ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
    rw [charFun_apply_real]
    have e := integral_re i
    simp only [RCLike.re_to_complex,Complex.exp_ofReal_mul_I_re] at e
    simpa only [Complex.ofReal_mul] using e.symm
  funext n
  have i : Integrable (Function.uncurry fun t r : ℝ => Real.cos (t*r)) ((timeLaw τ n).prod ν) := by
    apply Integrable.of_bound (by unfold Function.uncurry; fun_prop) 1
    exact ae_of_all _ fun p => Real.abs_cos_le_one _
  unfold average sample
  simp_rw [a]
  rw [integral_integral_swap i]
  exact integral_congr_ae (ae_of_all _ fun r => gaussian_cosine τ r n)

theorem average_criterion (ν : Measure ℝ) [IsFiniteMeasure ν] (a : ∀ᵐ r ∂ν, 0 ≤ r)
    {τ : ℝ} (ht : 0 < τ) :
    Halves (average τ fun t => (charFun ν t).re) ↔ ν (Ioo 0 τ⁻¹) = 0 := by
  rw [average_eq]
  exact gauss_iff (E := id) measurable_id a ht

/-- Scaled first differences. Their discrete convexity is preserved by
an arbitrary mixture of positive moment sequences. -/
def scaled (s : ℕ → ℝ) (n : ℕ) := 2^n * (s n - s (n+1))

def DropLaw (s : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ scaled s n) ∧ Monotone (fun n => scaled s (n+1) - scaled s n)

theorem sample_law (m : Measurable q) (a : ∀ᵐ x ∂μ, q x ∈ Icc (0:ℝ) 1) :
    DropLaw (sample μ q) := by
  have e : scaled (sample μ q) = residual μ q :=
    funext fun n => (residual_eq m a n).symm
  unfold DropLaw
  rw [e]
  refine ⟨fun n => ?_,residual_convex m a⟩
  apply integral_nonneg_of_ae
  filter_upwards [a] with x hx
  exact mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) hx.1) n) (sub_nonneg.mpr hx.2)

theorem halves_steps (s : ℕ → ℝ) :
    Halves s ↔ ∃ᶠ n in atTop, scaled s (n+1) ≤ scaled s n := by
  simp only [Halves,scaled,pow_succ (2:ℝ),mul_assoc]
  simp only [mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 2^(_ : ℕ))]

theorem DropLaw.halves_iff_antitone {s : ℕ → ℝ} (a : DropLaw s) :
    Halves s ↔ Antitone (scaled s) := by
  rw [halves_steps]
  constructor
  · intro h
    apply antitone_nat_of_succ_le
    intro n
    obtain ⟨k,hk,b⟩ := frequently_atTop.mp h n
    exact sub_nonpos.mp ((a.2 hk).trans (sub_nonpos.mpr b))
  · exact fun k => (Eventually.of_forall fun n => k (Nat.le_succ n)).frequently

theorem DropLaw.lower {s : ℕ → ℝ} (a : DropLaw s) (n k : ℕ) :
    k * max (scaled s (n+1) - scaled s n) 0 ≤ scaled s (n+k) := by
  rcases le_total (scaled s (n+1) - scaled s n) 0 with l|u
  · rw [max_eq_right l,mul_zero]
    exact a.1 _
  rw [max_eq_left u]
  induction k with
  | zero => simpa using a.1 n
  | succ k ih =>
    have b : scaled s (n+1) - scaled s n ≤ scaled s (n+k+1) - scaled s (n+k) :=
      a.2 (Nat.le_add_right n k)
    rw [Nat.cast_succ,← Nat.add_assoc]
    linarith only [ih,b]

variable [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]
  {s : X → ℕ → ℝ}

theorem scaled_mixture (μ : Measure X) [IsFiniteMeasure μ]
    (c : ∀ n, Continuous fun i => s i n) (n : ℕ) :
    scaled (fun k => ∫ i, s i k ∂μ) n = ∫ i, scaled (s i) n ∂μ := by
  have hi (k : ℕ) : Integrable (fun i => s i k) μ :=
    (c k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [scaled,integral_const_mul,integral_sub (hi n) (hi (n+1))]

omit [MeasurableSpace X] [CompactSpace X] [OpensMeasurableSpace X] in
theorem continuous_scaled (c : ∀ n, Continuous fun i => s i n) (n : ℕ) :
    Continuous (fun i => scaled (s i) n) :=
  continuous_const.mul ((c n).sub (c _))

theorem integrable_scaled (μ : Measure X) [IsFiniteMeasure μ]
    (c : ∀ n, Continuous fun i => s i n) (n : ℕ) :
    Integrable (fun i => scaled (s i) n) μ :=
  (continuous_scaled c n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem mixture_law (μ : Measure X) [IsFiniteMeasure μ]
    (c : ∀ n, Continuous fun i => s i n) (d : ∀ i, DropLaw (s i)) :
    DropLaw (fun k => ∫ i, s i k ∂μ) := by
  constructor
  · intro n
    rw [scaled_mixture μ c]
    exact integral_nonneg fun i => (d i).1 _
  intro n k nk
  simp only [scaled_mixture μ c]
  rw [← integral_sub (integrable_scaled μ c _) (integrable_scaled μ c _),
    ← integral_sub (integrable_scaled μ c _) (integrable_scaled μ c _)]
  exact integral_mono ((integrable_scaled μ c _).sub (integrable_scaled μ c _))
    ((integrable_scaled μ c _).sub (integrable_scaled μ c _)) (fun i => (d i).2 nk)

/-- A full-support average cannot hide a phase failing the late-time
test. The successful indices need not be prescribed in advance. -/
theorem mixture_iff (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (c : ∀ n, Continuous fun i => s i n) (d : ∀ i, DropLaw (s i)) :
    Halves (fun k => ∫ i, s i k ∂μ) ↔ ∀ i, Halves (s i) := by
  rw [(mixture_law μ c d).halves_iff_antitone]
  constructor
  · intro h i
    apply (d i).halves_iff_antitone.mpr
    apply antitone_nat_of_succ_le
    intro n
    let f : X → ℝ := fun j => max (scaled (s j) (n+1) - scaled (s j) n) 0
    have fc : Continuous f :=
      ((continuous_scaled c _).sub (continuous_scaled c _)).max continuous_const
    have fi : Integrable f μ :=
      fc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
    have fp : 0 ≤ f := fun _ => le_max_right _ _
    have z : ∫ j, f j ∂μ = 0 := by
      apply le_antisymm _ (integral_nonneg fp)
      by_contra! a
      obtain ⟨k,hk⟩ := exists_nat_gt (scaled (fun t => ∫ j, s j t ∂μ) 0 / ∫ j, f j ∂μ)
      apply ((div_lt_iff₀ a).mp hk).not_ge
      apply le_trans _ (h (Nat.zero_le (n+k)))
      rw [scaled_mixture μ c,← integral_const_mul]
      exact integral_mono (fi.const_mul _) (integrable_scaled μ c _) (fun j => (d j).lower n k)
    have e := (integral_eq_zero_iff_of_nonneg fp fi).mp z
    have l : f = 0 := Measure.eq_of_ae_eq e fc continuous_const
    exact sub_nonpos.mp ((le_max_left _ _).trans_eq (congrFun l i))
  · intro a n k nk
    rw [scaled_mixture μ c,scaled_mixture μ c]
    exact integral_mono (integrable_scaled μ c _) (integrable_scaled μ c _)
      (fun i => (d i).halves_iff_antitone.mp (a i) nk)

end
end Theory.WilsonMoments
