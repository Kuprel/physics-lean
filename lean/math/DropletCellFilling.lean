import math.DropletAffinePlane

/-!
# Which orbital occupations have the inertia of the filled disk?

Give each orbital capacity one and symmetric energy j+1/2.
The disk area fixes the total occupancy N. Even fractional, infinite
sequences with the disk energy must fill exactly the first N slots.
-/
namespace Theory.Droplet.Cell
noncomputable section
set_option autoImplicit false
open Finset

def energy (j : ℕ) : ℝ := j + 1/2

def filled (N j : ℕ) : ℝ := if j < N then 1 else 0

def moment (w f : ℕ → ℝ) := ∑' j, f j * w j

structure Disk (N : ℕ) (w : ℕ → ℝ) : Prop where
  capacity : ∀ j, w j ∈ Set.Icc (0:ℝ) 1
  flux : HasSum w (N:ℝ)
  inertia : HasSum (fun j => energy j * w j) (Affine.diskEnergy N)

variable {N : ℕ} {w : ℕ → ℝ}

theorem occupied (N : ℕ) (f : ℕ → ℝ) :
    HasSum (fun j => f j * filled N j) (∑ j ∈ range N, f j) := by
  have t : ∀ j ∉ range N, f j * filled N j = 0 := by
    intro j h
    simp [filled,mt mem_range.mpr h]
  have b : ∑ j ∈ range N, f j * filled N j = ∑ j ∈ range N, f j :=
    sum_congr rfl fun j h => by simp [filled,mem_range.mp h]
  rw [← b]
  exact hasSum_sum_of_ne_finset_zero t

theorem energy_total (N : ℕ) : ∑ j ∈ range N, energy j = Affine.diskEnergy N := by
  rw [Affine.disk_value]
  induction N with
  | zero => simp
  | succ N h =>
    rw [sum_range_succ,h,energy,Nat.cast_succ]
    ring

theorem filling (N : ℕ) : Disk N (filled N) := by
  refine ⟨fun j => ?_,?_,?_⟩
  · unfold filled
    split <;> simp
  · simpa using occupied N (fun _ => 1)
  rw [← energy_total]
  exact occupied N energy

theorem penalty (p : ∀ j, w j ∈ Set.Icc (0:ℝ) 1) (N j : ℕ) :
    0 ≤ (energy j - N) * (w j - filled N j) := by
  by_cases d : j < N
  · have s : (j:ℝ)+1 ≤ N := by exact_mod_cast d
    rw [filled,ite_eq_left d,energy]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr (p j).2)
  have s : (N:ℝ) ≤ j := by exact_mod_cast Nat.le_of_not_gt d
  rw [filled,ite_eq_right d,sub_zero,energy]
  exact mul_nonneg (by linarith) (p j).1

theorem Disk.unique (h : Disk N w) : w = filled N := by
  have v := filling N
  have a := (h.inertia.sub v.inertia).sub ((h.flux.sub v.flux).mul_left (N:ℝ))
  rw [sub_self,sub_self,mul_zero,sub_zero] at a
  have e : HasSum (fun j => (energy j - N) * (w j - filled N j)) 0 :=
    a.congr_fun fun _ => by ring
  funext j
  have t := (le_hasSum e j (fun k _ => penalty h.capacity N k)).antisymm (penalty h.capacity N j)
  have b : energy j - N ≠ 0 := by
    unfold energy
    rcases lt_or_ge j N with d|d
    · have s : (j:ℝ)+1 ≤ N := by exact_mod_cast d
      linarith
    have s : (N:ℝ) ≤ j := by exact_mod_cast d
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left b)

theorem Disk.moment_eq (h : Disk N w) (f : ℕ → ℝ) :
    moment w f = ∑ j ∈ range N, f j := by
  rw [h.unique,moment,(occupied N f).tsum_eq]

end
end Theory.Droplet.Cell
