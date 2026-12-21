import math.GraphDeficiency

/-!
# A common interval for analytic vectors and their translates by powers

For a sequence of iterated vectors, require convergence at the same
positive radius for each shifted sequence. This condition is stable
under finite linear combinations and one further shift.
-/
namespace Theory.AnalyticOrbit
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {v w : ℕ → H} {r t : ℝ}

def coeff (t : ℝ) (n : ℕ) := t^n / (n.factorial:ℝ)
def path (w : ℕ → H) (t : ℝ) := ∑' n, coeff t n • w n
def shift (w : ℕ → H) (n : ℕ) := w (n+1)

omit [NormedSpace ℝ H] in
def Regular (r : ℝ) (w : ℕ → H) : Prop :=
  ∀ k : ℕ, Summable fun n : ℕ => coeff r n * ‖w (n+k)‖

theorem at_zero (w : ℕ → H) : path w 0 = w 0 := by
  rw [path,tsum_eq_single 0 (fun n hn => by simp [coeff,zero_pow hn])]
  simp [coeff]

theorem term_bound (w : ℕ → H) (a : t ∈ Ioo (-r) r) (n : ℕ) :
    ‖coeff t n • w n‖ ≤ coeff r n * ‖w n‖ := by
  rw [norm_smul,Real.norm_eq_abs,coeff,coeff,abs_div,abs_pow,
    abs_of_nonneg (Nat.cast_nonneg n.factorial : (0:ℝ) ≤ n.factorial)]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (abs_lt.mpr a).le _) (by positivity)) (norm_nonneg _)

theorem derivative (n : ℕ) (t : ℝ) :
    HasDerivAt (fun z => coeff z (n+1)) (coeff t n) t := by
  have h : (n:ℝ) + 1 ≠ 0 := by positivity
  apply ((hasDerivAt_pow (n+1) t).div_const ((n+1).factorial:ℝ)).congr_deriv
  rw [coeff,Nat.factorial_succ,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_succ]
  field_simp

omit [NormedSpace ℝ H] in
theorem Regular.next (b : Regular r w) : Regular r (shift w) :=
  fun k => by simpa only [shift,Nat.add_assoc] using b (k+1)

omit [NormedSpace ℝ H] in
theorem Regular.add (b : Regular r w) (c : Regular r v) (p : 0 ≤ r) : Regular r (w+v) := by
  intro k
  refine Summable.of_nonneg_of_le ?_ ?_ ((b k).add (c k))
  · intro n
    unfold coeff
    positivity
  intro n
  simp only [Pi.add_apply,← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by unfold coeff; positivity)

theorem Regular.smul (b : Regular r w) (a : ℝ) : Regular r (a • w) := by
  intro k
  refine ((b k).mul_left ‖a‖).congr fun n => ?_
  rw [Pi.smul_apply,norm_smul,mul_left_comm]

variable [CompleteSpace H]

theorem Regular.series (b : Regular r w) (a : t ∈ Ioo (-r) r) :
    HasSum (fun n => coeff t n • w n) (path w t) :=
  (Summable.of_norm_bounded (b 0) (term_bound w a)).hasSum

theorem Regular.rate (b : Regular r w) (a : t ∈ Ioo (-r) r) :
    HasDerivAt (path w) (path (shift w) t) t := by
  have d := hasDerivAt_tsum_of_isPreconnected
    (g := fun n z => coeff z (n+1) • w (n+1))
    (g' := fun n z => coeff z n • shift w n)
    (b 1) isOpen_Ioo (convex_Ioo (-r) r).isPreconnected
    (fun n z _ => (derivative n z).smul_const (w (n+1)))
    (fun n _ hz => term_bound (shift w) hz n)
    a ((summable_nat_add_iff 1).mpr (b.series a).summable) a
  apply (d.const_add (w 0)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds a] with z hz
  simpa only [path,coeff,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_smul] using
    (b.series hz).summable.tsum_eq_zero_add

end
end Theory.AnalyticOrbit
