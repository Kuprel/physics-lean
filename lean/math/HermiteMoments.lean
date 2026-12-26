import math.HermiteLadder

/-!
# Exponential moments and Fourier uniqueness for Gaussian weights
-/
namespace Theory.Oscillator
open Complex MeasureTheory Filter Line CanonicalDomains SchwartzMap
open scoped InnerProductSpace Topology ContDiff Real ComplexConjugate
noncomputable section

open FourierTransform

theorem exp_transform {g : ℝ → ℂ} (hg : Integrable g)
    (hb : ∀ d : ℝ, Integrable (fun x : ℝ => Real.exp (d*|x|) * ‖g x‖))
    (hz : ∀ n : ℕ, (∫ x : ℝ, (x:ℂ)^n * g x) = 0) (z : ℂ) :
    (∫ x : ℝ, exp (z*x) * g x) = 0 := by
  let F (n : ℕ) (x : ℝ) := (n.factorial:ℂ)⁻¹ * (z*x)^n * g x
  let b (n : ℕ) (x : ℝ) := (n.factorial:ℝ)⁻¹ * (‖z‖*|x|)^n * ‖g x‖
  have hs (x : ℝ) : HasSum (fun n => b n x) (Real.exp (‖z‖*|x|) * ‖g x‖) := by
    simpa only [b,NormedSpace.expSeries_apply_eq,Real.exp_eq_exp_ℝ,smul_eq_mul] using
      (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (‖z‖*|x|)).mul_right ‖g x‖
  have ht : HasSum (fun n => ∫ x, F n x) (∫ x : ℝ, exp (z*x) * g x) := by
    refine hasSum_integral_of_dominated_convergence b ?_ ?_
      (.of_forall fun x => (hs x).summable) ?_ ?_
    · intro n
      exact AEStronglyMeasurable.mul (by fun_prop) hg.aestronglyMeasurable
    · intro n
      filter_upwards with x
      simp [F,b]
    · simp_rw [fun x => (hs x).tsum_eq]
      exact hb _
    · filter_upwards with x
      simpa only [F,NormedSpace.expSeries_apply_eq,exp_eq_exp_ℂ,smul_eq_mul] using
        (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (z*x)).mul_right (g x)
  have he (n : ℕ) : (∫ x, F n x) = 0 := by
    simp only [F,mul_pow,mul_assoc,integral_const_mul,hz,mul_zero]
  simp only [he] at ht
  exact ht.unique hasSum_zero

theorem moments_unique {g : ℝ → ℂ} (hg : Integrable g)
    (hb : ∀ d : ℝ, Integrable (fun x : ℝ => Real.exp (d*|x|) * ‖g x‖))
    (hz : ∀ n : ℕ, (∫ x : ℝ, (x:ℂ)^n * g x) = 0) :
    ∀ᵐ x, g x = 0 := by
  apply Weyl.Model.fourier_injective_zero hg
  intro ξ
  rw [Real.fourier_eq']
  convert! exp_transform hg hb hz (↑(-2 * π * ξ:ℝ) * I) using 1
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul,Real.inner_apply]
  push_cast
  ring_nf


variable {a : ℝ} (ha : 0 < a)

def weighted (d : ℝ) : S := schwartz (-(a:ℂ)) d 1 (by simp [ha])

theorem weighted_norm (d x : ℝ) : ‖weighted ha d x‖ =
    Real.exp (d*x) * ‖hermite ha 0 x‖ := by
  change ‖packet _ _ _ _‖ = _ * ‖packet (-(a:ℂ)) 0 1 x‖
  simp only [packet_norm,ofReal_re,zero_re,zero_mul,add_zero,norm_one,one_mul]
  rw [← Real.exp_add,add_comm]

theorem exponential_mem (d : ℝ) :
    MemLp (fun x => Real.exp (d*|x|) * ‖hermite ha 0 x‖) 2 volume := by
  refine (((weighted ha d).memLp 2 two_ne_zero volume).norm.add
    ((weighted ha (-d)).memLp 2 two_ne_zero volume).norm).of_le (by fun_prop) ?_
  filter_upwards with x
  rw [Pi.add_apply,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx,← weighted_norm ha]
    exact le_add_of_nonneg_right (norm_nonneg _)
  · rw [abs_of_neg (lt_of_not_ge hx),mul_neg,← neg_mul,← weighted_norm ha]
    exact le_add_of_nonneg_left (norm_nonneg _)

theorem annihilates_powers {f : H} (hf : ∀ n, ⟪vector ha n,f⟫_ℂ = 0)
    (r n : ℕ) : ⟪j ((X^r) (hermite ha n)),f⟫_ℂ = 0 := by
  induction r generalizing n with
  | zero => exact hf n
  | succ r ih =>
    have h : ⟪j ((X^r) (lower a (hermite ha n))),f⟫_ℂ = 0 := by
      cases n with
      | zero => rw [low_zero,map_zero,map_zero,inner_zero_left]
      | succ n => rw [low_succ,map_smul,map_smul,inner_smul_left,ih,mul_zero]
    have e : ⟪j ((X^r) (raise a (hermite ha n) + lower a (hermite ha n))),f⟫_ℂ = 0 := by
      rw [map_add,map_add,inner_add_left,step,ih,h,add_zero]
    rw [coordinate_sum,map_smul,map_smul,inner_smul_left] at e
    rw [pow_succ]
    exact (mul_eq_zero.mp e).resolve_left ((map_ne_zero _).mpr
      (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr ha.ne')))

theorem powers (r : ℕ) (g : S) (x : ℝ) : (X^r) g x = (x:ℂ)^r * g x := by
  induction r with
  | zero => rw [pow_zero,pow_zero,one_mul]; rfl
  | succ r ih =>
    rw [pow_succ']
    change X ((X^r) g) x = _
    rw [coord,ih,pow_succ']
    ring



theorem total : CyclicIsometry.Total (vector ha) := by
  intro f hf
  let g (x : ℝ) := f x * conj (hermite ha 0 x)
  have hi : Integrable g := (L2.integrable_inner (𝕜 := ℂ) (vector ha 0) f).congr (by
    filter_upwards [(hermite ha 0).coeFn_toLp two_ne_zero volume] with x hx
    change ⟪((hermite ha 0).toLp 2 volume) x,f x⟫_ℂ = _
    rw [hx,RCLike.inner_apply])
  have hb (d : ℝ) : Integrable (fun x : ℝ => Real.exp (d*|x|) * ‖g x‖) := by
    apply ((exponential_mem ha d).integrable_mul (Lp.memLp f).norm).congr
    filter_upwards with x
    rw [Pi.mul_apply]
    dsimp [g]
    rw [norm_mul,norm_conj]
    ring
  have hz (r : ℕ) : (∫ x : ℝ, (x:ℂ)^r * g x) = 0 := by
    have h := annihilates_powers ha hf r 0
    rw [L2.inner_def] at h
    refine (integral_congr_ae ?_).trans h
    let v := (X^r) (hermite ha 0)
    filter_upwards [v.coeFn_toLp two_ne_zero volume] with x hx
    change _ = ⟪(v.toLp 2 volume) x,f x⟫_ℂ
    rw [hx,RCLike.inner_apply]
    unfold v g
    rw [powers,map_mul,map_pow,conj_ofReal]
    ring
  apply Lp.ext
  filter_upwards [moments_unique hi hb hz,Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)]
    with x hx hy
  rw [hy,Pi.zero_apply]
  exact (mul_eq_zero.mp hx).resolve_right
    ((map_ne_zero _).mpr (by rw [vacuum]; exact exp_ne_zero _))



end
end Theory.Oscillator
