import Mathlib
import math.Irreducible

/-!
# Why the universal replica factor cannot be an exact trace spectrum

Let A be strictly positive. No summable nonnegative eigenvalue list has
power sums exp(-A (n-1/n)) for every positive integer n. After scaling
the eigenvalues by exp A, these sums would be exp(A/n). Their successive
differences have an inverse quadratic lower bound. Summability separates
the subunit eigenvalues from one, giving an exponential upper bound.

This test also covers an infinite trace-class spectrum. It does not
prevent an interval entropy law in a scaling limit or a continuation
of the normalized factor as abstract probability moments.
-/
namespace Theory.ReplicaCutoff
open Real Set Filter Topology
noncomputable section
variable {ι : Type*} {x : ι → ℝ} {A : ℝ}

theorem gap (hs : Summable x) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ i, x i < 1 → x i ≤ r := by
  have he : ∀ᶠ i in cofinite, x i < 1/2 :=
    hs.tendsto_cofinite_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))
  let s := {i | 1/2 ≤ x i ∧ x i < 1}
  have hf : s.Finite := (mem_cofinite.mp he).subset (fun i hi => not_lt.mpr hi.1)
  by_cases h : s.Nonempty
  · obtain ⟨j,hj,hm⟩ := s.exists_max_image x hf h
    refine ⟨x j,le_trans (by norm_num : (0:ℝ) ≤ 1/2) hj.1,hj.2,?_⟩
    intro i hi
    rcases le_total (x i) (1/2) with hu|hu
    · exact hu.trans hj.1
    exact hm i ⟨hu,hi⟩
  exact ⟨1/2,by norm_num,by norm_num,fun i hi => le_of_not_gt fun e => h ⟨i,e.le,hi⟩⟩

theorem spacing (ha : 0 < A) {t : ℝ} (ht : 0 < t) :
    A ≤ t * (t+1) * (exp (A/t) - exp (A/(t+1))) := by
  let u := A/t - A/(t+1)
  have h : t*(t+1)*u = A := by unfold u; field_simp; ring
  have hp : 0 ≤ u := sub_nonneg.mpr (div_le_div_of_nonneg_left ha.le ht (le_add_of_nonneg_right zero_le_one))
  have e : u ≤ exp (A/t) - exp (A/(t+1)) := by
    calc
      _ ≤ u * exp (A/(t+1)) :=
        le_mul_of_one_le_right hp (Real.one_le_exp_iff.mpr (by positivity))
      _ ≤ (exp u - 1) * exp (A/(t+1)) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp u]) (exp_pos _).le
      _ = _ := by rw [sub_mul,one_mul,← exp_add,show u + A/(t+1) = A/t by unfold u; ring]
  exact h.symm.le.trans (mul_le_mul_of_nonneg_left e (by positivity))

theorem slow {m : ℝ} (ha : 0 < A) (hx : ∀ i, 0 ≤ x i) (hs : HasSum x m)
    (moment : ∀ n : ℕ, HasSum (fun i => x i^(n+1)) (exp (A/(n+1)))) : False := by
  obtain ⟨r,hr,hr',sep⟩ := gap hs.summable
  have h (n : ℕ) : exp (A/(n+1)) - exp (A/((n:ℝ)+1+1)) ≤ r^n * m := by
    have hn := moment (n+1)
    push_cast at hn
    refine hasSum_le (fun i => ?_) ((moment n).sub hn) (hs.mul_left (r^n))
    have hi := hx i
    rw [pow_succ _ (n+1)]
    by_cases hi' : x i < 1
    · refine (sub_le_self _ (by positivity)).trans ?_
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hi (sep i hi') _) hi
    exact (sub_nonpos.mpr (le_mul_of_one_le_right (by positivity) (not_lt.mp hi'))).trans (by positivity)
  have le (n : ℕ) : A ≤ ((n:ℝ)+1) * (n+1+1) * (r^n * m) :=
    (spacing ha (by positivity : 0 < (n:ℝ)+1)).trans
      (mul_le_mul_of_nonneg_left (h n) (by positivity))
  have ht : Tendsto (fun n : ℕ => ((n:ℝ)+1) * (n+1+1) * (r^n * m)) atTop (𝓝 0) := by
    have h₀ := tendsto_pow_const_mul_const_pow_of_lt_one 0 hr hr'
    have h₁ := tendsto_pow_const_mul_const_pow_of_lt_one 1 hr hr'
    have h₂ := tendsto_pow_const_mul_const_pow_of_lt_one 2 hr hr'
    have e := ((h₂.add (h₁.const_mul 3)).add (h₀.const_mul 2)).mul_const m
    simp only [mul_zero,zero_mul,zero_add] at e
    exact e.congr fun n => by ring
  exact ha.not_ge (ge_of_tendsto ht (Eventually.of_forall le))

theorem obstruction (ha : 0 < A) (ρ : ι → ℝ) (hp : ∀ i, 0 ≤ ρ i)
    (moment : ∀ n : ℕ, HasSum (fun i => ρ i^(n+1))
      (exp (-A * ((n:ℝ)+1 - 1/(n+1))))) : False := by
  let x (i : ι) := exp A * ρ i
  have e (n : ℕ) : HasSum (fun i => x i^(n+1)) (exp (A/((n:ℝ)+1))) := by
    have h := (moment n).mul_left (exp A ^ (n+1))
    have he : exp A ^ (n+1) * exp (-A * ((n:ℝ)+1 - 1/(n+1))) = exp (A/(n+1)) := by
      rw [← exp_natCast_mul,← exp_add]
      congr 1
      push_cast
      ring
    rw [he] at h
    simpa only [x,mul_pow] using h
  have hs : HasSum x (exp A) := by simpa only [Nat.cast_zero,zero_add,div_one,pow_one] using e 0
  exact slow ha (fun i => mul_nonneg (exp_pos A).le (hp i)) hs e
end
end Theory.ReplicaCutoff
