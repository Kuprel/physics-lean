import Mathlib
import math.Irreducible

/-!
# Summing differences before bounding translation errors

Let f(j) be the overlap with a detector translated by j steps, with
copies spaced w apart. If distinct copies have nonpositive pairings,
the norm squared of their sum grows at most linearly. Apply the same
estimate to the difference measurement in each of the w residue
classes. This saves one factor of the number N of copies.
-/
namespace Theory.DetectorPacking
noncomputable section
set_option autoImplicit false
open Finset

theorem offsets (f : ℕ → ℝ) (m w : ℕ) :
    (∑ j ∈ range w, ∑ i : Fin m, (f (i.val*w+j)-f (i.val*w+j+1))) =
      f 0 - f (m*w) := by
  rw [sum_comm]
  have step (i : ℕ) :
      (∑ j ∈ range w, (f (i*w+j)-f (i*w+j+1))) = f (i*w)-f ((i+1)*w) := by
    simpa only [add_mul,one_mul,add_zero,add_assoc] using
      sum_range_sub' (fun k => f (i*w+k)) w
  simp_rw [step]
  rw [Fin.sum_univ_eq_sum_range (fun i => f (i*w)-f ((i+1)*w))]
  simpa only [zero_mul] using sum_range_sub' (fun i => f (i*w)) m

variable {N w : ℕ} {a V E : ℝ}

/-- Here a is the squared norm of one detector, V the target norm
squared and E the squared cost of a single translation. -/
theorem score (f : ℕ → ℝ) (n : 0 < N) (p : 0 < w) (ha : 0 ≤ a)
    (direct : 4*(∑ i : Fin N, f (i.val*w)) ≤ 4*V+N*a)
    (change : ∀ m ≤ N, ∀ j < w,
      4*((N:ℝ)*w)*(∑ i : Fin m, (f (i.val*w+j)-f (i.val*w+j+1))) ≤
        4*((N:ℝ)*w)^2*E + m*a) :
    (N:ℝ)*(2*f 0-a) ≤ 2*V + 2*((N:ℝ)*w)^2*E := by
  have one (m : ℕ) (b : m ≤ N) : 4*(f 0-f (m*w)) ≤ a + 4*N*(w:ℝ)^2*E := by
    have j := sum_le_sum (s := range w) (fun i hi => change m b i (mem_range.mp hi))
    rw [← mul_sum,offsets,sum_const,card_range,nsmul_eq_mul] at j
    have h : (m:ℝ)*a ≤ N*a :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast b) ha
    apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ)*w by positivity)
    linarith only [j,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) w)]
  have r := sum_le_sum (s := univ) (fun i _ => one (i : Fin N).val i.isLt.le)
  simp only [← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at r
  linarith only [direct,r]

theorem spread (f : ℕ → ℝ) (n : 0 < N) (p : 0 < w) (ha : 0 ≤ a)
    (direct : 4*(∑ i : Fin N, f (i.val*w)) ≤ 4*V+N*a)
    (change : ∀ m ≤ N, ∀ j < w,
      4*((N:ℝ)*w)*(∑ i : Fin m, (f (i.val*w+j)-f (i.val*w+j+1))) ≤
        4*((N:ℝ)*w)^2*E + m*a)
    (good : 4*V ≤ (N:ℝ)*(2*f 0-a)) :
    V ≤ ((N:ℝ)*w)^2*E := by
  linarith only [score f n p ha direct change,good]

/-- The required score fraction can decrease proportionally to
the detector width divided by the square root of time. -/
theorem choose_copies {C t W q : ℝ} (hc : 0 < C) (ht : 0 < t)
    (hw : 0 < W) (wide : W ≤ C*Real.sqrt t) (v : 0 < V)
    (gain : W*V ≤ C*Real.sqrt t*q) :
    ∃ N : ℕ, 0 < N ∧ 4*V ≤ N*q ∧ ((N:ℝ)*W)^2 ≤ 25*C^2*t := by
  have hq : 0 < q := pos_of_mul_pos_right ((mul_pos hw v).trans_le gain) (by positivity)
  let s := 4*(C*Real.sqrt t)/W
  have hs : 0 < s := by unfold s; positivity
  refine ⟨⌈s⌉₊,Nat.ceil_pos.mpr hs,?_,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.le_ceil s) hq.le)
    rw [show s = 4*(C*Real.sqrt t)/W from rfl,div_mul_eq_mul_div,le_div_iff₀ hw]
    linarith only [gain]
  have b := (lt_div_iff₀ hw).mp
    (show (⌈s⌉₊:ℝ)-1 < 4*(C*Real.sqrt t)/W from sub_lt_iff_lt_add.mpr
      (Nat.ceil_lt_add_one hs.le))
  have e : (⌈s⌉₊:ℝ)*W ≤ 5*(C*Real.sqrt t) := by linarith
  have h := pow_le_pow_left₀ (by positivity) e 2
  refine h.trans_eq ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt ht.le]
  ring

end
end Theory.DetectorPacking
