import Mathlib
import math.Irreducible

/-!
# An arbitrary detector on a row of adjacent slabs

Test the overlap at the first site. Control the second moment of
sums of successive copies by their length times D. A short initial
block has large overlap by the difference bound. Averaging all its
translates then finds a drop. No sign condition on overlaps or
on the correlations of successive copies enters this argument.
-/
namespace Theory.WallRun
noncomputable section
set_option autoImplicit false
open Finset

variable {N k : ℕ} {D P V U B W t δ : ℝ}

def ratio (B P : ℝ) := 1/(4*(B*P+1))

theorem ratio_bounds (b : 0 < B) (p : 0 < P) : 0 < ratio B P ∧ ratio B P ≤ 1 := by
  unfold ratio
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr
    (by linarith only [mul_pos b p])⟩

theorem count (n : 0 < N) (b : 0 < B) (p : 0 < P) :
    0 < ⌈ratio B P*N⌉₊ ∧ ⌈ratio B P*N⌉₊ ≤ N := by
  obtain ⟨a,c⟩ := ratio_bounds b p
  exact ⟨Nat.ceil_pos.mpr (by positivity),Nat.ceil_le.mpr
    (mul_le_of_le_one_left (Nat.cast_nonneg _) c)⟩

theorem drift (b : 0 < B) (p : 0 < P) (s : 0 < t) (v : 0 < V)
    (m : ((N:ℝ)*W)^2 ≤ P*t) (q : t*U ≤ B*V)
    {i : ℕ} (a : i < ⌈ratio B P*N⌉₊) :
    4*(N:ℝ)*i*W^2*U ≤ V := by
  have z := (Nat.lt_ceil.mp a).le
  have r := (ratio_bounds b p).1
  calc
    _ ≤ 4*(N:ℝ)*i*W^2*(B*V/t) := by
      exact mul_le_mul_of_nonneg_left ((le_div_iff₀ s).mpr (by rwa [mul_comm])) (by positivity)
    _ ≤ 4*(N:ℝ)*(ratio B P*N)*W^2*(B*V/t) := by gcongr
    _ = 4*ratio B P*((N:ℝ)*W)^2*(B*V/t) := by ring
    _ ≤ 4*ratio B P*(P*t)*(B*V/t) := by gcongr
    _ ≤ V := by
      unfold ratio
      field_simp
      linarith only [v]

def block (f : ℕ → ℝ) (k r : ℕ) := ∑ i ∈ range k, f (r+i)

theorem choose (f : ℕ → ℝ) (n : 0 < N) (e : 0 ≤ V)
    (len : δ*(N:ℝ) ≤ k) (base : 4*V ≤ (N:ℝ)*(2*f 0-D))
    (close : ∀ i < k, 8*N*(f 0-f i) ≤ (N:ℝ)*D + 4*V)
    (avg : ∀ i < k, 4*block f N i ≤ 4*V + N*D) :
    ∃ j < N, δ*V/4 ≤
      2*(1/4:ℝ)*(block f k 0 - block f k j) - (1/4:ℝ)^2*(k*D) := by
  have low : 8*(N:ℝ)*block f k 0 ≥ (k:ℝ)*(12*V+3*N*D) := by
    have h (i : ℕ) (t : i ∈ range k) : 12*V+3*N*D ≤ 8*N*f (0+i) := by
      rw [zero_add]
      linarith only [base,close i (mem_range.mp t)]
    simpa only [sum_const,card_range,nsmul_eq_mul,← mul_sum,block] using sum_le_sum h
  have upper : 4*(∑ j ∈ range N, block f k j) ≤ (k:ℝ)*(4*V+N*D) := by
    unfold block
    rw [sum_comm,mul_sum]
    have h := sum_le_sum (s:=range k) (fun i a => avg i (mem_range.mp a))
    simp only [block,sum_const,card_range,nsmul_eq_mul] at h
    simpa only [add_comm] using h
  obtain ⟨j,u,q⟩ : ∃ j ∈ range N, 4*N*block f k j ≤ (k:ℝ)*(4*V+N*D) := by
    by_contra! y
    have z := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr n.ne') y
    rw [sum_const,card_range,nsmul_eq_mul,← mul_sum] at z
    linarith only [z,mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg (α:=ℝ) N)]
  refine ⟨j,mem_range.mp u,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ) by exact_mod_cast n)
  linarith only [low,q,mul_le_mul_of_nonneg_right len e]

theorem translate (f : ℕ → ℝ) (n : 0 < N) (b : 0 < B) (p : 0 < P)
    (s : 0 < t) (v : 0 < V) (m : ((N:ℝ)*W)^2 ≤ P*t) (q : t*U ≤ B*V)
    (base : 4*V ≤ (N:ℝ)*(2*f 0-D))
    (close : ∀ i ≤ N, 8*(f 0-f i) ≤ D+16*i*W^2*U)
    (avg : ∀ i, 4*block f N i ≤ 4*V+N*D) :
    ∃ k, 0 < k ∧ k ≤ N ∧ ∃ j < N, ratio B P*V/4 ≤
      2*(1/4:ℝ)*(block f k 0 - block f k j) - (1/4:ℝ)^2*(k*D) := by
  obtain ⟨a,u⟩ := count n b p
  refine ⟨_,a,u,choose f n v.le (Nat.le_ceil _) base ?_ (fun i _ => avg i)⟩
  intro i h
  linarith only [drift b p s v m q h,
    mul_le_mul_of_nonneg_left (close i (h.le.trans u)) (Nat.cast_nonneg (α:=ℝ) N)]

end
end Theory.WallRun
