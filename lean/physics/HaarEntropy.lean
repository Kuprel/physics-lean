import math.HaarEntropy

/-!
# Fluctuations of the reduced entropy of a Haar-random pure state

Sample an array of independent complex Gaussian entries, then divide by
the Euclidean norm. The law of the resulting unit vector is invariant
under all unitaries. Work in nats throughout.
-/
namespace Theory.HaarEntropy
open MeasureTheory ProbabilityTheory Real Filter ReducedColumn
open scoped Topology
noncomputable section

def mean := ∫ z, entry z ∂stdGaussian ℂ
def fourth := ∫ z, entry z ^ 2 ∂stdGaussian ℂ

theorem mean_pos : 0 < mean := by
  have := diffuse
  have h : 0 ≤ entry := fun z => sq_nonneg _
  refine (integral_nonneg h).lt_of_ne ?_
  intro he
  have e := (integral_eq_zero_iff_of_nonneg h (moment.integrable (by norm_num))).mp he.symm
  obtain ⟨z,hz,ne⟩ := (e.and ((stdGaussian ℂ).ae_ne 0)).exists
  simp [entry,ne] at hz

variable (M I : Type) [Fintype M] [Fintype I]

local notation "m" => (Fintype.card M : ℝ)
local notation "n" => (Fintype.card I : ℝ)
local notation "data" => I → M → ℂ

theorem column_mean : (∫ v, weight v ∂column M) = m * mean :=
  average (moment.integrable (by norm_num))

theorem array_moments :
    (∫ x, (∑ j, weight (x j)^2) + (total x - n * (m*mean))^2 ∂samples M I)
      ≤ 2*n*m^2*fourth := by
  have p := column_moment M
  have int : Integrable (fun x : data => ∑ j, weight (x j)^2) (samples M I) :=
    integrable_finsetSum _ fun j _ =>
      (p.comp_measurePreserving (measurePreserving_eval (fun _ : I => column M) j)).integrable_sq
  have ct : MemLp (total (I := I)) 2 (samples M I) := columns p
  have v : (∫ x, (total x - n * (m*mean))^2 ∂samples M I) ≤
      n * ∫ z, weight z ^ 2 ∂column M := by
    rw [← column_mean M]
    exact centered p
  have q : (∫ x, ∑ j, weight (x j)^2 ∂samples M I) =
      n * ∫ z, weight z ^ 2 ∂column M := average p.integrable_sq
  have b : (∫ z, weight z ^ 2 ∂column M) ≤ m^2 * fourth := second moment
  have it : Integrable (fun x => (total x - n * (m*mean))^2) (samples M I) :=
    (ct.sub (memLp_const _)).integrable_sq
  rw [integral_add int it,q]
  linarith only [v,mul_le_mul_of_nonneg_left b (show 0 ≤ n by positivity)]

variable [Nonempty M] [Nonempty I] [DecidableEq M] [DecidableEq I]

/-- The coefficient is independent of both dimensions. -/
def constant := 32 * fourth / mean^2

theorem variance_bound :
    Var[entropy; samples M I] ≤ constant * (1 + log m + log n)^2 / n := by
  let A := n * (m*mean)
  let B := (1 + log m + log n)^2
  let Z := fun x : data => ∑ j, (entropy x - entropy (erase j x))^2
  let H := fun x : data => (∑ j, weight (x j)^2) + (total x - A)^2
  have p := column_moment M
  have ct : MemLp (total (I := I)) 2 (samples M I) := columns p
  have ih : Integrable H (samples M I) :=
    (integrable_finsetSum _ (fun j _ =>
      (p.comp_measurePreserving (measurePreserving_eval (fun _ : I => column M) j)).integrable_sq)).add
      (ct.sub (memLp_const A)).integrable_sq
  have e : A^2 * (∫ x, Z x ∂samples M I) ≤
      (8 * B) * (∫ x, H x ∂samples M I) := by
    rw [← integral_const_mul,← integral_const_mul]
    apply integral_mono_of_nonneg
    · exact ae_of_all _ fun _ => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · exact ih.const_mul _
    exact ae_of_all _ fun x => all_columns x A
  have r : (∫ x, H x ∂samples M I) ≤ 2*n*m^2*fourth := array_moments M I
  have am : 0 < mean := mean_pos
  have ha : 0 < A := by unfold A; positivity
  refine (comparison M I).trans ?_
  change 2 * (∫ x, Z x ∂samples M I) ≤ constant * B / n
  apply le_of_mul_le_mul_left _ (pow_pos ha 2)
  rw [show A^2 * (constant * B / n) = 2 * ((8*B) * (2*n*m^2*fourth)) by
    unfold A constant; field_simp; ring]
  linarith only [e,mul_le_mul_of_nonneg_left r (show 0 ≤ 8*B by unfold B; positivity)]

theorem coefficient_nonneg : 0 ≤ constant :=
  div_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)) (sq_nonneg _)

theorem upper_limit :
    Tendsto (fun t : ℝ => constant * (1 + log t + log t)^2 / t) atTop (𝓝 0) := by
  have h (k : ℕ) : Tendsto (fun t : ℝ => (log t)^k / t) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero
  have z := (((h 0).add ((h 1).const_mul 4)).add ((h 2).const_mul 4)).const_mul constant
  simp only [zero_add, mul_zero] at z
  convert z using 1
  ext t
  ring

/-- Fluctuations vanish along every growing family, uniformly in the
smaller dimension. -/
theorem concentration (a b : ℕ → ℕ) (ha : ∀ k, 0 < a k) (hab : ∀ k, a k ≤ b k)
    (hb : Tendsto b atTop atTop) :
    Tendsto (fun k => Var[entropy; samples (Fin (a k)) (Fin (b k))]) atTop (𝓝 0) := by
  refine squeeze_zero (fun k => variance_nonneg _ _) ?_
    (upper_limit.comp (tendsto_natCast_atTop_atTop.comp hb))
  intro k
  have : NeZero (a k) := ⟨(ha k).ne'⟩
  have : NeZero (b k) := ⟨((ha k).trans_le (hab k)).ne'⟩
  have r := variance_bound (Fin (a k)) (Fin (b k))
  simp only [Fintype.card_fin] at r
  refine r.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ 2) coefficient_nonneg) (by positivity))
  · have x := log_nonneg (show 1 ≤ (a k : ℝ) by exact_mod_cast ha k)
    have y := log_nonneg (show 1 ≤ (b k : ℝ) by exact_mod_cast (ha k).trans_le (hab k))
    positivity
  have e : log (a k) ≤ log (b k) :=
    log_le_log (by exact_mod_cast ha k) (by exact_mod_cast hab k)
  exact add_le_add_left (add_le_add_right e _) _

open WithLp NormedSpace

open Shannon Composite Universal

/-- In particular the variance goes to zero when both dimensions grow.
No value of the mean is assumed. -/
theorem fluctuations (a b : ℕ → ℕ) (ha : ∀ k, 0 < a k) (hab : ∀ k, a k ≤ b k)
    (hb : Tendsto b atTop atTop) :
    Tendsto (fun k => Var[subsystem (Fin (a k)) (Fin (b k)); haar (Fin (a k)) (Fin (b k))])
      atTop (𝓝 0) := by
  simp_rw [variance_identity]
  exact concentration a b ha hab hb

end
end Theory.HaarEntropy
