import Mathlib
import math.Irreducible

/-!
# A smooth spatial cutoff as a sum of unit translates

The transition region has fixed thickness. The exact sum formula
bounds the cost on the vacuum using translation invariance.
-/
namespace Theory.ChargeDecay
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace Classical

open Metric
open scoped SchwartzMap ContDiff

abbrev Three := EuclideanSpace ℝ (Fin 3)

def strip (l r x : ℝ) := smoothTransition (x+l) - smoothTransition (x-r)

def box (l r : ℝ) (x : Three) : ℂ := ↑(∏ j, strip l r (x j))

theorem box_smooth (l r : ℝ) : ContDiff ℝ ∞ (box l r) := by
  refine Complex.ofRealCLM.contDiff.comp (contDiff_prod (t := Finset.univ)
    (f := fun i : Fin 3 => fun x : Three => strip l r (x i)) ?_)
  intro i _
  have h : ContDiff ℝ ∞ (fun x : Three => x i) := (EuclideanSpace.proj i : Three →L[ℝ] ℝ).contDiff
  exact (smoothTransition.contDiff.comp (h.add contDiff_const)).sub
    (smoothTransition.contDiff.comp (h.sub contDiff_const))

theorem box_one {x : Three} {d : ℝ} (h : ‖x‖ ≤ d-1) : box d d x = 1 := by
  rw [box,Complex.ofReal_eq_one]
  apply Finset.prod_eq_one
  intro i _
  have j : |x i| ≤ d-1 := (PiLp.norm_apply_le x i).trans h
  obtain ⟨a,b⟩ := abs_le.mp j
  rw [strip,smoothTransition.one_of_one_le (by linarith),
    smoothTransition.zero_of_nonpos (by linarith),sub_zero]

theorem box_support {l r d : ℝ} (a : |l| ≤ d) (b : |r| ≤ d)
    {x : Three} (h : x ∈ tsupport (box l r)) (i : Fin 3) : |x i| ≤ d+1 := by
  have j : IsClosed {y : Three | |y i| ≤ d+1} := isClosed_le (by fun_prop) continuous_const
  refine closure_minimal (t := {y : Three | |y i| ≤ d+1}) ?_ j h
  intro y hy
  change |y i| ≤ d+1
  by_contra! p
  apply hy
  unfold box
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (show strip l r (y i) = 0 from ?_),
    Complex.ofReal_zero]
  obtain ⟨a₁,a₂⟩ := abs_le.mp a
  obtain ⟨b₁,b₂⟩ := abs_le.mp b
  rcases lt_abs.mp p with k|k
  · rw [strip,smoothTransition.one_of_one_le (by linarith),
      smoothTransition.one_of_one_le (by linarith),sub_self]
  rw [strip,smoothTransition.zero_of_nonpos (by linarith),
    smoothTransition.zero_of_nonpos (by linarith),sub_self]

theorem norm_three {d : ℝ} {x : Three} (h : ∀ i, |x i| ≤ d) : ‖x‖ ≤ 2*d := by
  have j (i : Fin 3) : ‖x i‖^2 ≤ d^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (h i) _
  have p : 0 ≤ d := (abs_nonneg _).trans (h 0)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_three]
  nlinarith only [j 0,j 1,j 2,sq_nonneg d]

theorem box_compact (l r : ℝ) : HasCompactSupport (box l r) := by
  refine (isCompact_closedBall (0:Three) (2*(max |l| |r| + 1))).of_isClosed_subset
    (isClosed_tsupport _) ?_
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  exact norm_three (box_support (le_max_left _ _) (le_max_right _ _) hx)

def cutoff (l r : ℝ) : 𝓢(Three,ℂ) := (box_compact l r).toSchwartzMap (box_smooth l r)

def center (n : ℕ) (i : Fin (2*n)) : ℝ := (i.val:ℝ) - n

theorem strip_sum (n : ℕ) (x : ℝ) :
    strip n n x = ∑ i : Fin (2*n), strip 0 1 (x-center n i) := by
  let u (k : ℕ) := smoothTransition (x + n - k)
  have j (i : Fin (2*n)) : strip 0 1 (x-center n i) = u i - u (i.val+1) := by
    unfold strip center u
    rw [Nat.cast_succ,show x - (i.val - (n:ℝ)) + 0 = x+n-i.val by ring,
      show x - (i.val - (n:ℝ)) - 1 = x+n-(i.val+1) by ring]
  simp_rw [j]
  rw [Fin.sum_univ_eq_sum_range (fun i => u i - u (i+1)),Finset.sum_range_sub']
  simp only [u,strip,Nat.cast_zero,sub_zero,Nat.cast_mul,Nat.cast_ofNat]
  rw [show x+n-2*(n:ℝ) = x-n by ring]

abbrev Grid (n : ℕ) := Fin 3 → Fin (2*n)

def shift (n : ℕ) (p : Grid n) : Three := WithLp.toLp 2 (fun i => center n (p i))

theorem cutoff_sum (n : ℕ) (x : Three) :
    cutoff n n x = ∑ p : Grid n, cutoff 0 1 (x-shift n p) := by
  change box n n x = ∑ p : Grid n, box 0 1 (x-shift n p)
  unfold box
  simp_rw [strip_sum n]
  rw [Fintype.prod_sum,Complex.ofReal_sum]
  rfl

end
end Theory.ChargeDecay
