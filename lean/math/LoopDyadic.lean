import Mathlib
import math.Irreducible

/-!
# Dyadic slopes from three loop values

For a convex row the successive dyadic slopes increase. A uniform
upper bound on one three-time log ratio makes the corrected slopes
decrease. The two sequences then bracket a finite limiting rate.
-/
namespace Theory.LoopBounds.Dyadic
noncomputable section
set_option autoImplicit false

open Set Filter Topology

def time (n : ℕ) : ℝ := 2^n

def rate (g : ℝ → ℝ) (n : ℕ) :=
  (g (2*time n)-g (time n))/time n

def high (g : ℝ → ℝ) := ⨆ n : ℕ, rate g n

def ratioLog (g : ℝ → ℝ) (n : ℕ) :=
  2*g (time n)+g (4*time n)-3*g (2*time n)

def Bound (g : ℝ → ℝ) (C : ℝ) := ∀ n, ratioLog g n ≤ C

theorem time_pos (n : ℕ) : 0 < time n := by unfold time; positivity

theorem twice (n : ℕ) : time (n+1) = 2*time n := by rw [time,time,pow_succ,mul_comm]

theorem time_large : Tendsto time atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)

variable {g : ℝ → ℝ} {C : ℝ}

theorem rate_mono (h : ConvexOn ℝ (Ioi 0) g) : Monotone (rate g) := by
  apply monotone_nat_of_le_succ
  intro n
  have t := time_pos n
  have m := h.slope_mono_adjacent (y:=2*time n) t
    (show 0 < 4*time n by positivity) (by linarith) (by linarith)
  unfold rate
  rw [twice,show 2*(2*time n) = 4*time n by ring]
  rwa [show 2*time n-time n = time n by ring,
    show 4*time n-2*time n = 2*time n by ring] at m

theorem ratio_eq (g : ℝ → ℝ) (n : ℕ) :
    ratioLog g n = (rate g (n+1) - rate g n)*(2*time n) := by
  have h := time_pos n
  unfold ratioLog rate
  rw [twice,show 2*(2*time n) = 4*time n by ring]
  field_simp
  ring

theorem Bound.correction (b : Bound g C) : Antitone (fun n => rate g n+C/time n) := by
  apply antitone_nat_of_succ_le
  intro n
  have p := time_pos n
  have m := b n
  rw [ratio_eq] at m
  rw [twice]
  field_simp
  linarith

theorem Bound.tail (b : Bound g C) (c : 0 ≤ C) {m n : ℕ} (h : n ≤ m) :
    rate g m ≤ rate g n+C/time n :=
  (le_add_of_nonneg_right (div_nonneg c (time_pos m).le)).trans (b.correction h)

theorem Bound.finite (b : Bound g C) (c : 0 ≤ C) :
    BddAbove (range (rate g)) := by
  refine ⟨rate g 0 + C/time 0,?_⟩
  rintro _ ⟨m,rfl⟩
  exact b.tail c (Nat.zero_le _)

theorem Bound.bracket (b : Bound g C) (c : 0 ≤ C)
    (h : ConvexOn ℝ (Ioi 0) g) (n : ℕ) :
    rate g n ≤ high g ∧ high g ≤ rate g n+C/time n := by
  refine ⟨le_ciSup (b.finite c) n,ciSup_le fun m => ?_⟩
  rcases le_total n m with e|e
  · exact b.tail c e
  exact (rate_mono h e).trans (b.tail c le_rfl)

end
end Theory.LoopBounds.Dyadic
