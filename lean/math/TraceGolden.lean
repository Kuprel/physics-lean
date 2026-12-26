import math.TraceStrip

/-!
# The Golden-Thompson inequality for many matrices

Let h_0,…,h_(T-1) be self-adjoint elements of a C*-algebra with a trace. If the L² norms of the products of the
exponentials exp((1+iy) h_t) are bounded for all real y by √M, then the trace of exp(2 ∑ h_t) is at most M. The
proof is that of Sutter, Berta and Tomamichel. It uses interpolation for the product of the exp(z h_t) at the
points z = 1/2^n, and the limit n → ∞.
-/

set_option autoImplicit false

namespace Theory.TraceGolden
open Complex NormedSpace Finset Theory.TraceNorm Theory.TraceState Theory.TraceStrip
noncomputable section

variable {A : Type*} [CStarAlgebra A]

/-- The product of the exponentials of z h_t in the order of t. -/
def product (h : ℕ → A) (z : ℂ) : ℕ → A
  | 0 => 1
  | T+1 => product h z T * exp (z • h T)

/-! ## Norms of exponentials -/

theorem norm_exp_le [Nontrivial A] (x : A) : ‖exp x‖ ≤ Real.exp ‖x‖ := by
  have r : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * ‖x‖^n) (Real.exp ‖x‖) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa only [smul_eq_mul] using exp_series_hasSum_exp' (𝕂 := ℝ) ‖x‖
  rw [exp_eq_tsum ℂ]
  refine tsum_of_norm_bounded r fun n => ?_
  rw [_root_.norm_smul,norm_inv,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_pow_le x n) (by positivity)

/-- The exponential of an imaginary multiple of a self-adjoint element is unitary. -/
theorem exp_unitary {h : A} (sa : IsSelfAdjoint h) (y : ℝ) : exp ((y * I : ℂ) • h) ∈ unitary A := by
  have k := (selfAdjoint.expUnitary (y • (⟨h,sa⟩ : selfAdjoint A))).2
  rw [selfAdjoint.expUnitary_coe] at k
  convert k using 2
  change _ = I • (y • h)
  rw [← Complex.coe_smul,smul_smul,mul_comm]

theorem norm_exp_smul_le [Nontrivial A] {h : A} (sa : IsSelfAdjoint h) (z : ℂ) :
    ‖exp (z • h)‖ ≤ Real.exp (|z.re| * ‖h‖) := by
  let _ : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have e : exp (z • h) = exp ((z.re : ℂ) • h) * exp ((z.im * I : ℂ) • h) := by
    rw [← exp_add_of_commute (((Commute.refl h).smul_left _).smul_right _),← add_smul,Complex.re_add_im]
  have u : ‖exp ((z.im * I : ℂ) • h)‖ = 1 := CStarRing.norm_of_mem_unitary (exp_unitary sa _)
  rw [e]
  refine (_root_.norm_mul_le _ _).trans ?_
  rw [u,mul_one]
  refine (norm_exp_le _).trans_eq ?_
  rw [_root_.norm_smul,Complex.norm_real,Real.norm_eq_abs]

/-! ## The product -/

theorem product_unitary {h : ℕ → A} (sa : ∀ t, IsSelfAdjoint (h t)) (y : ℝ) (T : ℕ) :
    product h (y * I) T ∈ unitary A := by
  induction T with
  | zero => exact one_mem _
  | succ T ih => exact mul_mem ih (exp_unitary (sa T) y)

theorem norm_product_le [Nontrivial A] {h : ℕ → A} (sa : ∀ t, IsSelfAdjoint (h t)) (z : ℂ) (T : ℕ) :
    ‖product h z T‖ ≤ Real.exp (|z.re| * ∑ t ∈ range T, ‖h t‖) := by
  induction T with
  | zero => simp [product]
  | succ T ih =>
    rw [sum_range_succ,mul_add,Real.exp_add]
    exact (_root_.norm_mul_le _ _).trans
      (mul_le_mul ih (norm_exp_smul_le (sa T) z) (_root_.norm_nonneg _) (Real.exp_pos _).le)

theorem product_differentiable (h : ℕ → A) (T : ℕ) : Differentiable ℂ fun z => product h z T := by
  induction T with
  | zero => exact differentiable_const _
  | succ T ih => exact ih.mul (differentiable_exp_smul_const ℂ (h T))

@[simp] theorem product_zero (h : ℕ → A) (T : ℕ) : product h 0 T = 1 := by
  induction T with
  | zero => rfl
  | succ T ih => simp [product,ih]

/-- The derivative of the product at 0 is the sum. -/
theorem product_deriv (h : ℕ → A) (T : ℕ) :
    HasDerivAt (fun z : ℂ => product h z T) (∑ t ∈ range T, h t) 0 := by
  induction T with
  | zero => simpa [product] using hasDerivAt_const (0:ℂ) (1:A)
  | succ T ih =>
    have k := ih.mul (hasDerivAt_exp_smul_const (h T) (0:ℂ))
    simp only [product_zero,zero_smul,NormedSpace.exp_zero,mul_one,one_mul] at k
    rw [sum_range_succ]
    exact k

/-! ## The limit of the powers -/

theorem norm_pow_sub_le [Nontrivial A] {a b : A} {B : ℝ} (hB : 1 ≤ B) (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) (m : ℕ) :
    ‖a^m - b^m‖ ≤ m * B^m * ‖a - b‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : a^(m+1) - b^(m+1) = a^m * (a - b) + (a^m - b^m) * b := by
      rw [pow_succ,pow_succ]
      noncomm_ring
    have d := _root_.norm_nonneg (a - b)
    have p : 0 ≤ B^m := by positivity
    have h1 : ‖a^m * (a - b)‖ ≤ B^m * B * ‖a - b‖ := by
      refine (_root_.norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ d)
      exact ((norm_pow_le a m).trans (pow_le_pow_left₀ (_root_.norm_nonneg a) ha m)).trans
        (le_mul_of_one_le_right p hB)
    have h2 : ‖(a^m - b^m) * b‖ ≤ m * B^m * ‖a - b‖ * B :=
      (_root_.norm_mul_le _ _).trans (mul_le_mul ih hb (_root_.norm_nonneg b) (by positivity))
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    push_cast
    ring

/-- If q(0) = 1 and the derivative of q at 0 is x, then q(1/m)^m converges to exp x. -/
theorem tendsto_pow [Nontrivial A] {q : ℝ → A} {x : A} (q0 : q 0 = 1) (hq : HasDerivAt q x 0) {c : ℝ}
    (hc : ∀ r, 0 ≤ r → ‖q r‖ ≤ Real.exp (r * c)) :
    Filter.Tendsto (fun n : ℕ => q (1/2^n)^2^n) Filter.atTop (nhds (exp x)) := by
  let _ : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hx : HasDerivAt (fun r : ℝ => exp (r • x)) x 0 := by
    simpa using hasDerivAt_exp_smul_const x (0:ℝ)
  have lim : Filter.Tendsto (fun n : ℕ => (1/2^n : ℝ)) Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Filter.Eventually.of_forall fun n => ?_⟩
    · simpa only [one_div,inv_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2:ℝ)⁻¹) (by norm_num) (by norm_num)
    · exact (by positivity : (1/2^n : ℝ) ≠ 0)
  -- the difference of q(1/m) and exp(x/m), multiplied by m, converges to 0
  have d := (hasDerivAt_iff_tendsto_slope_zero.mp (hq.sub hx)).comp lim
  have d' := (d.norm).const_mul (Real.exp (max c ‖x‖))
  simp only [sub_self,_root_.norm_zero,mul_zero] at d'
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => _root_.norm_nonneg _) (fun n => ?_) d')
  have p : (0:ℝ) < 2^n := by positivity
  have r0 : (0:ℝ) ≤ 1/2^n := by positivity
  have e : exp x = exp ((1/2^n : ℝ) • x)^2^n := by
    rw [← NormedSpace.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    push_cast
    rw [mul_one_div_cancel p.ne',one_smul]
  have a1 : ‖q (1/2^n)‖ ≤ Real.exp (1/2^n * max c ‖x‖) :=
    (hc _ r0).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left _ _) r0))
  have b1 : ‖exp ((1/2^n : ℝ) • x)‖ ≤ Real.exp (1/2^n * max c ‖x‖) := by
    refine (norm_exp_le _).trans (Real.exp_le_exp.mpr ?_)
    rw [_root_.norm_smul,Real.norm_of_nonneg r0]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) r0
  have B1 : 1 ≤ Real.exp (1/2^n * max c ‖x‖) :=
    Real.one_le_exp (mul_nonneg r0 ((_root_.norm_nonneg x).trans (le_max_right _ _)))
  have k := norm_pow_sub_le B1 a1 b1 (2^n)
  rw [← e] at k
  refine k.trans_eq ?_
  rw [← Real.exp_natCast_mul]
  simp only [Function.comp_apply,zero_add,Pi.sub_apply,q0,zero_smul,NormedSpace.exp_zero,sub_self,sub_zero]
  rw [_root_.norm_smul,norm_inv,Real.norm_of_nonneg r0]
  push_cast
  rw [← mul_assoc ((2:ℝ)^n),mul_one_div_cancel p.ne',one_mul,one_div,inv_inv]
  ring

/-- The powers of the product at 1/m converge to the exponential of the sum. -/
theorem tendsto_product [Nontrivial A] {h : ℕ → A} (sa : ∀ t, IsSelfAdjoint (h t)) (T : ℕ) :
    Filter.Tendsto (fun n : ℕ => (star (product h ((1/2^n : ℝ) : ℂ) T) * product h ((1/2^n : ℝ) : ℂ) T)^2^n)
      Filter.atTop (nhds (exp ((2:ℂ) • ∑ t ∈ range T, h t))) := by
  have d : HasDerivAt (fun r : ℝ => product h (r : ℂ) T) (∑ t ∈ range T, h t) 0 := by
    have o : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 0 := HasDerivAt.ofReal_comp (hasDerivAt_id (0:ℝ))
    have g : HasDerivAt (fun z : ℂ => product h z T) (∑ t ∈ range T, h t) ((0:ℝ) : ℂ) := product_deriv h T
    have k := HasDerivAt.scomp (0:ℝ) g o
    rw [one_smul] at k
    exact k
  have s : star (∑ t ∈ range T, h t) = ∑ t ∈ range T, h t := by
    rw [star_sum]
    exact sum_congr rfl fun t _ => (sa t).star_eq
  have k := d.star.mul d
  simp only [Complex.ofReal_zero,product_zero,star_one,mul_one,one_mul,s] at k
  rw [← two_smul ℂ] at k
  refine tendsto_pow (q := fun r : ℝ => star (product h (r : ℂ) T) * product h (r : ℂ) T)
    (c := 2 * ∑ t ∈ range T, ‖h t‖) (by simp) k fun r hr => ?_
  have b := norm_product_le sa (r : ℂ) T
  rw [Complex.ofReal_re,abs_of_nonneg hr] at b
  rw [CStarRing.norm_star_mul_self]
  refine (mul_le_mul b b (_root_.norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  ring_nf

/-- **The Golden-Thompson inequality for many self-adjoint elements.** If the squares of the L² norms of the
products of the exp((1+iy) h_t) are at most M for all real y, then the trace of exp(2 ∑ h_t) is at most M. -/
theorem golden (s : State A) {h : ℕ → A} (sa : ∀ t, IsSelfAdjoint (h t)) (T : ℕ) {M : ℝ}
    (hM : ∀ y : ℝ, s.trace.norm 0 (product h (1 + y * I) T) ^ 2 ≤ M) :
    (s.map (exp ((2:ℂ) • ∑ t ∈ range T, h t))).re ≤ M := by
  have nt : Nontrivial A := nontrivial_of_ne 1 0 fun e => by
    have o := s.one
    rw [e,map_zero] at o
    exact zero_ne_one o
  have M0 : 0 ≤ M := (sq_nonneg _).trans (hM 0)
  have hd : DiffContOnCl ℂ (fun z => product h z T) (HadamardThreeLines.verticalStrip 0 1) :=
    (product_differentiable h T).diffContOnCl
  have hb : ∀ z ∈ HadamardThreeLines.verticalClosedStrip 0 1,
      ‖product h z T‖ ≤ Real.exp (∑ t ∈ range T, ‖h t‖) := fun z hz => by
    refine (norm_product_le sa z T).trans (Real.exp_le_exp.mpr ?_)
    rw [abs_of_nonneg hz.1]
    exact mul_le_of_le_one_left (sum_nonneg fun _ _ => _root_.norm_nonneg _) hz.2
  have bound (n : ℕ) : (s.map ((star (product h ((1/2^n : ℝ) : ℂ) T) *
      product h ((1/2^n : ℝ) : ℂ) T)^2^n)).re ≤ M := by
    have k := strip s hd hb (M₀ := 1) (M₁ := √M)
      (fun y => (CStarRing.norm_of_mem_unitary (product_unitary sa y T)).le)
      (fun y => Real.le_sqrt_of_sq_le (hM y)) n
    rw [Real.one_rpow,one_mul] at k
    rw [← s.trace_map,← s.trace.norm_pow]
    refine (pow_le_pow_left₀ (s.trace.norm_nonneg _ _) k _).trans_eq ?_
    have e : (√M ^ (1/2^n : ℝ))^2^n = √M := by
      have q := Real.rpow_inv_natCast_pow (Real.sqrt_nonneg M) (pow_ne_zero n (two_ne_zero (α := ℕ)))
      push_cast at q
      rwa [one_div]
    rw [pow_succ,pow_mul,e,Real.sq_sqrt M0]
  have c : Continuous fun a : A => (s.map a).re := Complex.continuous_re.comp s.map.continuous
  exact le_of_tendsto ((c.tendsto _).comp (tendsto_product sa T)) (Filter.Eventually.of_forall bound)

end
end Theory.TraceGolden
