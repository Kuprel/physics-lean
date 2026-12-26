import Mathlib
import math.Irreducible

/-!
# A logarithmic cutoff on the square lattice

`cone K u v` is one at the origin of ℤ² and zero when |u| or |v| is at least K. In between it falls
like the harmonic numbers H_n of the distance n = max |u| |v|. The sum of its squared differences
over all edges in one direction is at most 4/H_K (`cone_first`, `cone_second`), so it tends to
zero as K → ∞. This is the reason why random walks on ℤ² are recurrent.

`choose_radius` gives a radius K with K⁴ ≤ r and 1 + log r ≤ 5 H_K.
-/

set_option autoImplicit false

namespace Theory.LogarithmicCutoff
open Finset
noncomputable section

/-- The harmonic numbers as real numbers. -/
def level (n : ℕ) : ℝ := (harmonic n : ℝ)

theorem level_zero : level 0 = 0 := by simp [level]

theorem level_succ (n : ℕ) : level (n+1) = level n + 1/(n+1) := by
  rw [level,level,harmonic_succ]
  push_cast
  ring

theorem level_mono : Monotone level := monotone_nat_of_le_succ fun n => by
  rw [level_succ]
  have : (0:ℝ) ≤ 1/(n+1) := by positivity
  linarith only [this]

theorem level_one : level 1 = 1 := by
  rw [level_succ,level_zero]
  norm_num

theorem one_le_level {K : ℕ} (h : 1 ≤ K) : 1 ≤ level K := level_one ▸ level_mono h

theorem level_le (n : ℕ) : level n ≤ n := by
  induction n with
  | zero => simp [level_zero]
  | succ n ih =>
    rw [level_succ]
    have : (1:ℝ)/(n+1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith only [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    push_cast
    linarith only [ih,this]

/-- One at n = 0 and zero from n = K on. -/
def fade (K n : ℕ) : ℝ := 1 - level (min n K) / level K

variable {K : ℕ}

theorem fade_zero (K : ℕ) : fade K 0 = 1 := by simp [fade,level_zero]

theorem fade_far (h : 1 ≤ K) {n : ℕ} (hn : K ≤ n) : fade K n = 0 := by
  have := one_le_level h
  rw [fade,min_eq_right hn,div_self (by linarith only [this]),sub_self]

theorem fade_range (h : 1 ≤ K) (n : ℕ) : 0 ≤ fade K n ∧ fade K n ≤ 1 := by
  have k := one_le_level h
  have a : level (min n K) ≤ level K := level_mono (min_le_right _ _)
  have b : 0 ≤ level (min n K) := level_zero ▸ level_mono (Nat.zero_le _)
  constructor
  · rw [fade,sub_nonneg]
    exact div_le_one_of_le₀ a (by linarith only [k])
  rw [fade,sub_le_self_iff]
  exact div_nonneg b (by linarith only [k])

theorem fade_step (n : ℕ) (hn : n < K) : fade K n - fade K (n+1) = 1/((n+1) * level K) := by
  have k := one_le_level (Nat.one_le_of_lt hn)
  have k0 : level K ≠ 0 := by linarith only [k]
  rw [fade,fade,min_eq_left hn.le,min_eq_left (Nat.succ_le_of_lt hn),level_succ]
  field_simp
  ring

theorem fade_flat (h : 1 ≤ K) {n : ℕ} (hn : K ≤ n) : fade K n - fade K (n+1) = 0 := by
  rw [fade_far h hn,fade_far h (hn.trans n.le_succ),sub_self]

/-- The cutoff in the plane. -/
def cone (K : ℕ) (u v : ℤ) : ℝ := fade K (max u.natAbs v.natAbs)

theorem cone_symm (K : ℕ) (u v : ℤ) : cone K u v = cone K v u := by rw [cone,cone,max_comm]

theorem cone_zero (K : ℕ) : cone K 0 0 = 1 := by simp [cone,fade_zero]

theorem cone_range (h : 1 ≤ K) (u v : ℤ) : 0 ≤ cone K u v ∧ cone K u v ≤ 1 := fade_range h _

theorem cone_far (h : 1 ≤ K) {u v : ℤ} (hu : K ≤ u.natAbs ∨ K ≤ v.natAbs) : cone K u v = 0 :=
  fade_far h (hu.elim (fun a => a.trans (le_max_left _ _)) fun a => a.trans (le_max_right _ _))

/-- The inner end of the edge from u to u+1. -/
def inner (u : ℤ) : ℕ := min u.natAbs (u+1).natAbs

theorem cone_step (K : ℕ) (u v : ℤ) : (cone K u v - cone K (u+1) v)^2 =
    if v.natAbs ≤ inner u then (fade K (inner u) - fade K (inner u + 1))^2 else 0 := by
  have c : (u.natAbs = inner u ∧ (u+1).natAbs = inner u + 1) ∨
      (u.natAbs = inner u + 1 ∧ (u+1).natAbs = inner u) := by
    unfold inner
    omega
  split_ifs with h
  · rcases c with ⟨a,b⟩ | ⟨a,b⟩
    · rw [cone,cone,a,b,max_eq_left h,max_eq_left (h.trans (Nat.le_succ _))]
    rw [cone,cone,a,b,max_eq_left h,max_eq_left (h.trans (Nat.le_succ _))]
    ring
  have h' : inner u + 1 ≤ v.natAbs := by omega
  have h'' : inner u ≤ v.natAbs := by omega
  rcases c with ⟨a,b⟩ | ⟨a,b⟩
  · rw [cone,cone,a,b,max_eq_right h',max_eq_right h'',sub_self]
    norm_num
  rw [cone,cone,a,b,max_eq_right h',max_eq_right h'',sub_self]
  norm_num

/-- The squared differences along one line. -/
theorem line_sum (h : 1 ≤ K) (u : ℤ) :
    ∑ v ∈ Icc (-(K:ℤ)) K, (cone K u v - cone K (u+1) v)^2 ≤
      if inner u < K then 2 / ((inner u + 1) * level K^2) else 0 := by
  have k := one_le_level h
  simp only [cone_step]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have c : (({v ∈ Icc (-(K:ℤ)) K | v.natAbs ≤ inner u}).card : ℝ) ≤ 2 * inner u + 1 := by
    have s : {v ∈ Icc (-(K:ℤ)) K | v.natAbs ≤ inner u} ⊆ Icc (-(inner u:ℤ)) (inner u) := by
      intro v hv
      have := (mem_filter.mp hv).2
      rw [mem_Icc]
      omega
    have b := card_le_card s
    rw [Int.card_Icc] at b
    have b' : ({v ∈ Icc (-(K:ℤ)) K | v.natAbs ≤ inner u}).card ≤ 2 * inner u + 1 := by omega
    exact_mod_cast b'
  split_ifs with n
  · rw [fade_step _ n]
    refine (mul_le_mul_of_nonneg_right c (sq_nonneg _)).trans ?_
    have i0 : (0:ℝ) ≤ inner u := Nat.cast_nonneg _
    rw [div_pow,one_pow,mul_pow,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    have l0 : 0 < level K^2 := by positivity
    nlinarith only [mul_nonneg i0 l0.le,l0,mul_nonneg (mul_nonneg i0 i0) l0.le]
  rw [fade_flat h (not_lt.mp n)]
  norm_num

theorem sum_line (f : ℤ → ℝ) (K : ℕ) : ∑ u ∈ Icc (-(K:ℤ)) K, f u =
    ∑ n ∈ range (K+1), f n + ∑ n ∈ range K, f (-(n:ℤ) - 1) := by
  have e : Icc (-(K:ℤ)) K = (range (K+1)).image (fun n : ℕ => (n:ℤ)) ∪
      (range K).image fun n : ℕ => -(n:ℤ) - 1 := by
    ext u
    simp only [mem_Icc,mem_union,mem_image,mem_range]
    constructor
    · intro h
      by_cases p : 0 ≤ u
      · exact Or.inl ⟨u.toNat,by omega,by omega⟩
      exact Or.inr ⟨(-u-1).toNat,by omega,by omega⟩
    rintro (⟨n,hn,rfl⟩ | ⟨n,hn,rfl⟩) <;> omega
  rw [e,sum_union,sum_image fun a _ b _ h => by exact_mod_cast h,
    sum_image fun a _ b _ h => by simpa using h]
  rw [disjoint_left]
  intro u hu hv
  obtain ⟨n,_,rfl⟩ := mem_image.mp hu
  obtain ⟨m,_,h⟩ := mem_image.mp hv
  omega

/-- **The energy of the cutoff in the first direction.** -/
theorem cone_first (h : 1 ≤ K) : ∑ u ∈ Icc (-(K:ℤ)) K, ∑ v ∈ Icc (-(K:ℤ)) K,
    (cone K u v - cone K (u+1) v)^2 ≤ 4 / level K := by
  have k := one_le_level h
  refine (sum_le_sum fun u _ => line_sum h u).trans ?_
  rw [sum_line]
  have a (n : ℕ) : inner n = n := by unfold inner; omega
  have b (n : ℕ) : inner (-(n:ℤ) - 1) = n := by unfold inner; omega
  simp only [a,b]
  rw [sum_range_succ,ite_eq_right (lt_irrefl K),add_zero]
  have c : ∑ n ∈ range K, (if n < K then 2 / (((n:ℝ) + 1) * level K^2) else 0) =
      2 / level K := by
    have e (n : ℕ) (hn : n ∈ range K) : (if n < K then 2 / (((n:ℝ) + 1) * level K^2) else 0) =
        2 / level K^2 * (level (n+1) - level n) := by
      rw [ite_eq_left (mem_range.mp hn),level_succ]
      field_simp
      ring
    rw [sum_congr rfl e,← mul_sum,sum_range_sub,level_zero,sub_zero]
    field_simp
  rw [c]
  exact le_of_eq (by ring)

/-- **The energy of the cutoff in the second direction.** -/
theorem cone_second (h : 1 ≤ K) : ∑ u ∈ Icc (-(K:ℤ)) K, ∑ v ∈ Icc (-(K:ℤ)) K,
    (cone K u v - cone K u (v+1))^2 ≤ 4 / level K := by
  rw [sum_comm]
  refine (le_of_eq ?_).trans (cone_first h)
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by
    rw [cone_symm K v u,cone_symm K v (u+1)]

/-- The radius for the length r. -/
theorem choose_radius {r : ℕ} (hr : 1 ≤ r) : ∃ K : ℕ, 1 ≤ K ∧ K^4 ≤ r ∧
    1 + Real.log r ≤ 5 * level K := by
  let s := Nat.sqrt r
  let K := Nat.sqrt s
  have a : s*s ≤ r := Nat.sqrt_le r
  have b : K*K ≤ s := Nat.sqrt_le s
  have a' : r < (s+1)*(s+1) := Nat.lt_succ_sqrt r
  have b' : s < (K+1)*(K+1) := Nat.lt_succ_sqrt s
  have s1 : 1 ≤ s := Nat.sqrt_pos.mpr hr
  have K1 : 1 ≤ K := Nat.sqrt_pos.mpr s1
  refine ⟨K,K1,?_,?_⟩
  · calc K^4 = (K*K)*(K*K) := by ring
      _ ≤ s*s := Nat.mul_le_mul b b
      _ ≤ r := a
  have c : r ≤ (K+1)^4 := by
    have d : s + 1 ≤ (K+1)*(K+1) := b'
    calc r ≤ (s+1)*(s+1) := a'.le
      _ ≤ ((K+1)*(K+1))*((K+1)*(K+1)) := Nat.mul_le_mul d d
      _ = (K+1)^4 := by ring
  have r0 : (0:ℝ) < r := by exact_mod_cast hr
  have e : Real.log r ≤ 4 * Real.log (K+1 : ℕ) := by
    have := Real.log_le_log r0 (show (r:ℝ) ≤ ((K+1 : ℕ) : ℝ)^4 by exact_mod_cast c)
    rwa [Real.log_pow] at this
  have f : Real.log (K+1 : ℕ) ≤ level K := by exact_mod_cast log_add_one_le_harmonic K
  have k := one_le_level K1
  linarith only [e,f,k]

end
end Theory.LogarithmicCutoff
