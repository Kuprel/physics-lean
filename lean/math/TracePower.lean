import math.TraceState

/-!
# Complex powers of k*k + ε

Let k be an element of a C*-algebra and ε > 0. Then R = k*k + ε is positive and invertible, and
`power R w = exp(w log R)` is an entire function of w. The powers with natural exponents are the usual ones
(`power_nat`), the powers with imaginary exponents are unitary (`power_unitary`), and k R^(-1/2) is a
contraction (`half_norm`). These facts are used in two interpolation arguments.
-/

set_option autoImplicit false

namespace Theory.TracePower
open Complex NormedSpace Filter Topology Theory.TraceNorm Theory.TraceState
open scoped ComplexConjugate
noncomputable section

variable {A : Type*} [CStarAlgebra A]

/-- The positive element k*k + ε. -/
def base (k : A) (ε : ℝ) : A := star k * k + algebraMap ℝ A ε

/-- The complex powers of a positive element. -/
def power (R : A) (w : ℂ) : A := exp (w • CFC.log R)

theorem base_self (k : A) (ε : ℝ) : IsSelfAdjoint (base k ε) :=
  (IsSelfAdjoint.star_mul_self k).add (IsSelfAdjoint.algebraMap A (IsSelfAdjoint.all ε))

theorem log_self (R : A) : IsSelfAdjoint (CFC.log R) := IsSelfAdjoint.log

theorem power_add (R : A) (w z : ℂ) : power R (w + z) = power R w * power R z := by
  unfold power
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  rw [add_smul]
  exact exp_add_of_commute (((Commute.refl _).smul_left w).smul_right z)

@[simp] theorem power_zero (R : A) : power R 0 = 1 := by
  unfold power
  rw [zero_smul,NormedSpace.exp_zero]

theorem conj_two : conj (2:ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2

theorem power_star (R : A) (w : ℂ) : star (power R w) = power R (conj w) := by
  unfold power
  rw [star_exp,star_smul,(log_self R).star_eq,Complex.star_def]

theorem power_unitary (R : A) {w : ℂ} (hw : w.re = 0) : star (power R w) * power R w = 1 := by
  rw [power_star,← power_add]
  have e : conj w + w = 0 := by
    apply Complex.ext
    · rw [add_re,conj_re,hw,add_zero,zero_re]
    · rw [add_im,conj_im,neg_add_cancel,zero_im]
  rw [e,power_zero]

theorem power_comm (R : A) (w z : ℂ) : power R w * power R z = power R z * power R w := by
  rw [← power_add,← power_add,add_comm]

theorem power_diff (R : A) : Differentiable ℂ (power R) := fun w =>
  (hasDerivAt_exp_smul_const (CFC.log R) w).differentiableAt

/-- In a C*-algebra the norm of 1 is at most 1. It is 0 in the trivial algebra. -/
theorem one_norm : ‖(1:A)‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial A with h | h
  · rw [Subsingleton.elim (1:A) 0,_root_.norm_zero]
    exact zero_le_one
  · exact CStarRing.norm_one.le

theorem isometry_norm {u : A} (hu : star u * u = 1) : ‖u‖ ≤ 1 := by
  have h : ‖u‖ * ‖u‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self,hu]
    exact one_norm
  nlinarith only [h,norm_nonneg u]

/-- The norm of the exponential. The norm of 1 need not be 1. -/
theorem exp_norm (a : A) : ‖exp a‖ ≤ Real.exp ‖a‖ := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have h : HasSum (fun n : ℕ => ‖a‖ ^ n / n.factorial) (Real.exp ‖a‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact expSeries_div_hasSum_exp ‖a‖
  rw [exp_eq_tsum ℂ]
  refine tsum_of_norm_bounded h fun n => ?_
  rw [_root_.norm_smul,norm_inv,Complex.norm_natCast,inv_mul_eq_div]
  gcongr
  cases n with
  | zero => simpa using one_norm (A := A)
  | succ n => exact norm_pow_le' a n.succ_pos

/-- The norm of R^w is at most exp(|Re w| ‖log R‖), for all imaginary parts of w. -/
theorem power_norm (R : A) (w : ℂ) : ‖power R w‖ ≤ Real.exp (|w.re| * ‖CFC.log R‖) := by
  -- the factor with the imaginary exponent is unitary
  have e : power R w = power R (w.re : ℂ) * power R (w.im * I) := by rw [← power_add,re_add_im]
  have u : ‖power R (w.im * I)‖ ≤ 1 := isometry_norm (power_unitary R (by simp))
  have v : ‖power R (w.re : ℂ)‖ ≤ Real.exp (|w.re| * ‖CFC.log R‖) := by
    refine (exp_norm _).trans_eq ?_
    rw [_root_.norm_smul,Complex.norm_real,Real.norm_eq_abs]
  rw [e]
  refine (_root_.norm_mul_le _ _).trans ?_
  have x := mul_le_mul_of_nonneg_left u (norm_nonneg (power R (w.re : ℂ)))
  rw [mul_one] at x
  exact x.trans v

/-- The power with exponent 1 is R itself. -/
theorem power_one {k : A} {ε : ℝ} (hε : 0 < ε) : power (base k ε) 1 = base k ε := by
  let _ := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  unfold power
  rw [one_smul]
  refine CFC.exp_log _ ?_
  rcases subsingleton_or_nontrivial A with h | h
  · exact ⟨(Subsingleton.elim _ _).le,isUnit_of_subsingleton _⟩
  have e : IsStrictlyPositive (algebraMap ℝ A ε) := isStrictlyPositive_algebraMap hε
  exact e.nonneg_add (star_mul_self_nonneg k)

/-- The powers with natural exponents are the usual ones. -/
theorem power_nat {k : A} {ε : ℝ} (hε : 0 < ε) (m : ℕ) : power (base k ε) m = base k ε ^ m := by
  induction m with
  | zero => rw [Nat.cast_zero,power_zero,pow_zero]
  | succ m ih => rw [Nat.cast_succ,power_add,ih,power_one hε,pow_succ]

/-- The element k (k*k+ε)^(-1/2) is a contraction. -/
theorem half_norm {k : A} {ε : ℝ} (hε : 0 < ε) : ‖k * power (base k ε) (-(1/2))‖ ≤ 1 := by
  let _ := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  set r := power (base k ε) (-(1/2)) with hr
  have r1 : star r = r := by rw [hr,power_star]; congr 1; simp [conj_two]
  -- r (k*k + ε) r = 1
  have r2 : r * base k ε * r = 1 := by
    rw [← power_one hε,hr,← power_add,← power_add]
    norm_num
  have e : star (k * r) * (k * r) = 1 - star ((√ε) • r) * ((√ε) • r) := by
    rw [star_smul,star_trivial √ε,smul_mul_smul_comm,Real.mul_self_sqrt hε.le,star_mul,r1,← r2,base,
      Algebra.algebraMap_eq_smul_one]
    simp only [mul_add,add_mul,mul_assoc,smul_mul_assoc,mul_smul_comm,one_mul]
    abel
  have h : ‖star (k * r) * (k * r)‖ ≤ 1 := by
    refine (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg _)).mpr ?_
    rw [e]
    exact sub_le_self _ (star_mul_self_nonneg _)
  rw [CStarRing.norm_star_mul_self] at h
  nlinarith only [h,norm_nonneg (k * r)]

variable (s : State A)

/-- The square of the norm of level 0 of R^(P/2) is the trace of R^P. -/
theorem square_norm {k : A} {ε : ℝ} (hε : 0 < ε) (P : ℕ) :
    s.trace.norm 0 (power (base k ε) ((P:ℂ)/2)) ^ 2 = (s.map (base k ε ^ P)).re := by
  have c : conj ((P:ℂ)/2) = (P:ℂ)/2 := by simp [conj_two]
  rw [s.trace.norm_zero_sq,s.trace_map,power_star,c,← power_add,add_halves,power_nat hε]

theorem base_trace_nonneg {k : A} {ε : ℝ} (hε : 0 < ε) (P : ℕ) : 0 ≤ (s.map (base k ε ^ P)).re := by
  rw [← square_norm s hε P]
  exact sq_nonneg _

/-- The trace of R^(P-1) k*k. -/
theorem base_split (k : A) (ε : ℝ) {P : ℕ} (hP : 1 ≤ P) :
    s.map (base k ε ^ (P-1) * (star k * k)) = s.map (base k ε ^ P) - ε * s.map (base k ε ^ (P-1)) := by
  have e : star k * k = base k ε - (ε:ℂ) • 1 := by
    rw [base,Algebra.algebraMap_eq_smul_one,Complex.coe_smul,add_sub_cancel_right]
  rw [e,mul_sub,← pow_succ,Nat.sub_add_cancel hP,map_sub,mul_smul_comm,mul_one,map_smul,smul_eq_mul]

/-- The trace of R^(P-1) k*k is at most the trace of R^P. -/
theorem edge_norm {k : A} {ε : ℝ} (hε : 0 < ε) {P : ℕ} (hP : 1 ≤ P) :
    s.trace.norm 0 (k * power (base k ε) (((P:ℂ) - 1)/2)) ^ 2 ≤ (s.map (base k ε ^ P)).re := by
  have c : conj (((P:ℂ) - 1)/2) = ((P:ℂ) - 1)/2 := by simp [conj_two]
  have d : ((P:ℂ) - 1)/2 + ((P:ℂ) - 1)/2 = ((P-1 : ℕ) : ℂ) := by rw [add_halves,Nat.cast_sub hP,Nat.cast_one]
  have e : s.map (star (k * power (base k ε) (((P:ℂ) - 1)/2)) * (k * power (base k ε) (((P:ℂ) - 1)/2))) =
      s.map (base k ε ^ (P-1) * (star k * k)) := by
    rw [star_mul,power_star,c,← power_nat hε,← d,power_add]
    generalize power (base k ε) (((P:ℂ) - 1)/2) = r
    rw [mul_assoc r r,s.comm r (r * _)]
    simp only [mul_assoc]
  rw [s.trace.norm_zero_sq,s.trace_map,e,base_split s k ε hP,sub_re,re_ofReal_mul]
  exact sub_le_self _ (mul_nonneg hε.le (base_trace_nonneg s hε _))

/-- The trace of (k*k+ε)^P converges to the trace of (k*k)^P for ε → 0. -/
theorem base_limit (k : A) (P : ℕ) :
    Tendsto (fun ε : ℝ => (s.map (base k ε ^ P)).re) (𝓝 0) (𝓝 (s.map ((star k * k) ^ P)).re) := by
  have c : Continuous (fun ε : ℝ => (s.map (base k ε ^ P)).re) :=
    continuous_re.comp (s.map.continuous.comp
      ((continuous_const.add (continuous_algebraMap ℝ A)).pow P))
  have h := c.tendsto 0
  simp only [base,map_zero,add_zero] at h
  exact h

end
end Theory.TracePower
