import Mathlib
import math.Irreducible

/-!
# Recovering entropy from integer moments

The k-th input is the mean trace of the (k+1)-st power. Its iterated
backward-sign difference at zero weights an eigenvalue x by x(1−x)^k.
Dividing these by k and summing from one therefore recovers entropy.
For rational moment formulas we compute this limit by telescoping,
using only the values at nonnegative integers.
-/
namespace Theory.MomentEntropy
open Finset Filter
open scoped Topology
noncomputable section

def diff (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, i => f i
  | k+1, i => diff f k i - diff f k (i+1)

def estimate (f : ℕ → ℝ) (N : ℕ) :=
  ∑ k ∈ range N, diff f (k+1) 0 / (k+1 : ℝ)

structure Recovers (f : ℕ → ℝ) (s : ℝ) : Prop where
  vanish : Tendsto (fun k => diff f k 0) atTop (𝓝 0)
  entropy : Tendsto (estimate f) atTop (𝓝 s)

variable {f g : ℕ → ℝ} {s t : ℝ}

theorem constant (x : ℝ) : Recovers (fun _ => x) 0 := by
  have e (k i : ℕ) : diff (fun _ => x) (k+1) i = 0 := by
    induction k generalizing i with
    | zero => simp [diff]
    | succ k ih => rw [diff,ih,ih,sub_self]
  constructor
  · refine (tendsto_add_atTop_iff_nat 1).mp ?_
    simp only [e]
    exact tendsto_const_nhds
  unfold estimate
  simp only [e,zero_div,sum_const_zero]
  exact tendsto_const_nhds

theorem Recovers.scale (hf : Recovers f s) (a : ℝ) : Recovers (fun i => a * f i) (a*s) := by
  have e (k i : ℕ) : diff (fun j => a * f j) k i = a * diff f k i := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih => rw [diff,diff.eq_2 f (k := k),ih,ih,mul_sub]
  constructor
  · simp only [e]
    simpa using hf.vanish.const_mul a
  unfold estimate
  simpa only [estimate,e,mul_div_assoc,← Finset.mul_sum] using hf.entropy.const_mul a

theorem Recovers.add (hf : Recovers f s) (hg : Recovers g t) :
    Recovers (fun i => f i + g i) (s+t) := by
  have e (k i : ℕ) : diff (fun j => f j + g j) k i = diff f k i + diff g k i := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih => rw [diff,diff.eq_2 f (k := k),diff.eq_2 g (k := k),ih,ih]; ring
  constructor
  · simp only [e]
    simpa using hf.vanish.add hg.vanish
  unfold estimate
  simpa only [estimate,e,add_div,Finset.sum_add_distrib] using hf.entropy.add hg.entropy

/-- Multiplication of the moments by their index corresponds to a
first difference times its order. -/
private theorem recurrence {a : ℝ} (e : ∀ i, f i = (i+a)*g i) (k i : ℕ) :
    diff f (k+1) i = (i+a) * diff g (k+1) i +
      (k+1 : ℝ) * (diff g (k+1) i - diff g k i) := by
  induction k generalizing i with
  | zero => simp [diff,e]; ring
  | succ k ih =>
    rw [diff,ih,ih,diff.eq_2 g (k := k+1),diff.eq_2 g (k := k) i]
    push_cast
    ring

/-- Division by i+a is a stable averaging recursion when a ≥ 1. -/
theorem Recovers.div (hf : Recovers f s) {a : ℝ} (ha : 1 ≤ a) :
    Recovers (fun i => f i / (i+a)) ((s + f 0 / a) / a) := by
  let g := fun i : ℕ => f i / (i+a)
  have h : 0 < a := zero_lt_one.trans_le ha
  have e (i : ℕ) : diff f (i+1) 0 = a * diff g (i+1) 0 +
      (i+1 : ℝ) * (diff g (i+1) 0 - diff g i 0) := by
    simpa only [Nat.cast_zero,zero_add] using
      recurrence (f := f) (g := g) (a := a) (fun j => (mul_div_cancel₀ _ (by positivity)).symm) i 0
  have bd (k : ℕ) :
      (k+1 : ℝ) * |diff g k 0| ≤ ∑ i ∈ range (k+1), |diff f i 0| := by
    induction k with
    | zero =>
      simp only [Nat.cast_zero,zero_add,one_mul,diff,sum_range_one,g,abs_div,abs_of_pos h]
      exact div_le_self (abs_nonneg _) ha
    | succ k ih =>
      have step : (a+(k+1 : ℝ)) * diff g (k+1) 0 =
          diff f (k+1) 0 + (k+1 : ℝ) * diff g k 0 := by linarith only [e k]
      rw [sum_range_succ, Nat.cast_add,Nat.cast_one]
      have t := abs_add_le (diff f (k+1) 0) ((k+1 : ℝ) * diff g k 0)
      rw [← step,abs_mul,abs_of_pos (show 0 < a+(k+1 : ℝ) by positivity),
        abs_mul,abs_of_pos (show 0 < (k+1 : ℝ) by positivity)] at t
      linarith only [ih,t,mul_le_mul_of_nonneg_right ha (abs_nonneg (diff g (k+1) 0))]
  have v : Tendsto (fun k => diff g k 0) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    have z := hf.vanish.abs.cesaro.comp (tendsto_add_atTop_nat 1)
    rw [abs_zero] at z
    refine squeeze_zero (fun _ => norm_nonneg _) ?_ z
    intro k
    simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,Real.norm_eq_abs]
    rw [← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm]
    exact bd k
  refine ⟨v,?_⟩
  have z := ((hf.entropy.sub v).add_const (f 0 / a)).div_const a
  rw [sub_zero] at z
  apply z.congr'
  apply Eventually.of_forall
  intro N
  have eq (i : ℕ) : diff f (i+1) 0 / (i+1 : ℝ) =
      a * (diff g (i+1) 0 / (i+1 : ℝ)) + (diff g (i+1) 0 - diff g i 0) := by
    rw [e,add_div,mul_div_assoc,mul_div_cancel_left₀ _ (by positivity)]
  change (estimate f N - diff g N 0 + f 0 / a) / a = estimate g N
  simp only [estimate,eq,sum_add_distrib,← Finset.mul_sum]
  rw [sum_range_sub (fun k => diff g k 0),div_eq_iff h.ne',diff.eq_1]
  simp only [g,Nat.cast_zero,zero_add]
  ring

theorem Recovers.ratio (hf : Recovers f s) {a : ℝ} (ha : 1 ≤ a) (b : ℝ) :
    Recovers (fun i => f i * ((i+b)/(i+a)))
      ((b/a)*s + (b-a)*f 0/a^2) := by
  have h := hf.add ((hf.div ha).scale (b-a))
  have pos : 0 < a := zero_lt_one.trans_le ha
  convert h using 1
  · funext i
    field_simp
    ring
  field_simp
  ring

theorem Recovers.sum {J : Type} (T : Finset J) {v : J → ℕ → ℝ} {w : J → ℝ}
    (h : ∀ j ∈ T, Recovers (v j) (w j)) : Recovers (fun i => ∑ j ∈ T, v j i) (∑ j ∈ T, w j) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using constant 0
  | @insert j T hj ih =>
    simp only [sum_insert hj]
    exact (h _ (mem_insert_self _ _)).add (ih fun k hk => h _ (mem_insert_of_mem hk))

theorem Recovers.product (hf : Recovers f s) {J : Type} (T : Finset J) (a : J → ℝ)
    (ha : ∀ j ∈ T, 1 ≤ a j) :
    Recovers (fun i => f i * ∏ j ∈ T, a j / (i+a j))
      (s + f 0 * ∑ j ∈ T, 1 / a j) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using hf
  | @insert j T hj ih =>
    have h := ha j (mem_insert_self _ _)
    have pos := zero_lt_one.trans_le h
    have hn (k) (hk : k ∈ T) := ha k (mem_insert_of_mem hk)
    have e : (∏ k ∈ T, a k / ((0:ℕ)+a k)) = 1 :=
      prod_eq_one fun k hk => by simpa using div_self (zero_lt_one.trans_le (hn k hk)).ne'
    have u := ((ih hn).div h).scale (a j)
    simp only [e,mul_one] at u
    simp only [prod_insert hj,sum_insert hj]
    convert u using 1
    · funext i; ring
    field_simp
    ring

open MeasureTheory Real

section
variable {D : Type} [Fintype D]

def powers (p : D → ℝ) (i : ℕ) := ∑ j, (p j)^(i+1)

theorem weights (p : D → ℝ) (k i : ℕ) :
    diff (powers p) k i = ∑ j, (p j)^(i+1) * (1-p j)^k := by
  induction k generalizing i with
  | zero => simp [diff,powers]
  | succ k ih =>
    rw [diff,ih,ih,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring

theorem pointwise {p : D → ℝ} (hp : ∀ j, p j ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (estimate (powers p)) atTop (𝓝 (∑ j, negMulLog (p j))) := by
  have h (j : D) : Tendsto (fun N => ∑ k ∈ range N, p j * (1-p j)^(k+1) / (k+1 : ℝ))
      atTop (𝓝 (negMulLog (p j))) := by
    rcases (hp j).1.eq_or_lt with e|e
    · simp [← e]
    have l : |1-p j| < 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (hp j).2)]; linarith
    have a := (hasSum_pow_div_log_of_abs_lt_one l).tendsto_sum_nat.const_mul (p j)
    simpa only [sub_sub_cancel,negMulLog,mul_neg,neg_mul,mul_sum,mul_div_assoc] using a
  have z := tendsto_finsetSum univ (fun j _ => h j)
  apply z.congr'
  exact Eventually.of_forall fun N => by
    simp only [estimate,weights,zero_add,pow_one,Finset.sum_div]
    rw [sum_comm]

/-- Only the sums of eigenvalue powers have to be measurable. No choice
of measurable ordered eigenvectors is needed. -/
theorem mean {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (p : Ω → D → ℝ)
    (hp : ∀ᵐ x ∂μ, ∀ j, p x j ∈ Set.Icc (0:ℝ) 1)
    (hi : ∀ i, Integrable (fun x => powers (p x) i) μ)
    (he : Integrable (fun x => ∑ j, negMulLog (p x j)) μ)
    (r : Recovers (fun i => ∫ x, powers (p x) i ∂μ) s) :
    (∫ x, ∑ j, negMulLog (p x j) ∂μ) = s := by
  let F := fun x => powers (p x)
  let A := fun i => ∫ x, F x i ∂μ
  have d (k i : ℕ) : Integrable (fun x => diff (F x) k i) μ ∧
      (∫ x, diff (F x) k i ∂μ) = diff A k i := by
    induction k generalizing i with
    | zero => exact ⟨hi i,rfl⟩
    | succ k ih =>
      simp only [diff]
      exact ⟨(ih i).1.sub (ih (i+1)).1,by rw [integral_sub (ih i).1 (ih (i+1)).1,
        (ih i).2,(ih (i+1)).2]⟩
  have term (k : ℕ) : Integrable (fun x => diff (F x) (k+1) 0 / (k+1 : ℝ)) μ :=
    (d _ _).1.div_const _
  have e (N : ℕ) : (∫ x, estimate (F x) N ∂μ) = estimate A N := by
    unfold estimate
    rw [integral_finsetSum _ (fun k _ => term k)]
    exact sum_congr rfl fun k _ => by rw [integral_div,(d _ _).2]
  refine tendsto_nhds_unique
    (tendsto_integral_of_dominated_convergence (F := fun N x => estimate (F x) N) _
      (fun N => (integrable_finsetSum _ (fun k _ => term k)).aestronglyMeasurable)
      he ?_ ?_) (by simp only [e]; exact r.entropy)
  · intro N
    filter_upwards [hp] with x hx
    have pos (k : ℕ) : 0 ≤ diff (F x) (k+1) 0 / (k+1 : ℝ) := by
      rw [show F x = powers (p x) from rfl,weights]
      exact div_nonneg (sum_nonneg fun j _ => mul_nonneg (pow_nonneg (hx j).1 _)
        (pow_nonneg (sub_nonneg.mpr (hx j).2) _)) (by positivity)
    have mono : Monotone (estimate (F x)) := monotone_nat_of_le_succ fun k => by
      rw [estimate,estimate,sum_range_succ]; exact le_add_of_nonneg_right (pos k)
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ estimate (F x) N from sum_nonneg fun k _ => pos k)]
    exact mono.ge_of_tendsto (pointwise hx) N
  filter_upwards [hp] with x hx
  exact pointwise hx
end

end
end Theory.MomentEntropy
