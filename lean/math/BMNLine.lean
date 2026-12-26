import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.LinearCombination

/-!
# Reflecting jumps on a finite segment
-/
namespace Theory.PlaneWave
noncomputable section
set_option autoImplicit false

open Matrix
abbrev Gap (J : ℕ) := Fin (J+1)
abbrev Line (J : ℕ) := Gap J → ℝ
abbrev Operator (J : ℕ) := Matrix (Gap J) (Gap J) ℝ

variable {J : ℕ}

def read (u : Line J) (p : ℕ) := if hp : p ≤ J then u ⟨p,Nat.lt_succ_of_le hp⟩ else 0

@[simp] theorem read_val (u : Line J) (i : Gap J) : read u i.val = u i :=
  dite_eq_left (Nat.le_of_lt_succ i.isLt)

theorem read_at (u : Line J) {p : ℕ} (h : p ≤ J) :
    read u p = u ⟨p,by omega⟩ := dite_eq_left h

def EvenLine (u : Line J) := ∀ p ≤ J, read u (J-p) = read u p

def backward (d : ℕ) (u : Line J) (p : ℕ) :=
  if d ≤ p then read u p - read u (p-d) else 0

def forward (d : ℕ) (u : Line J) (p : ℕ) :=
  if p+d ≤ J then read u p - read u (p+d) else 0

def jump (J d : ℕ) : Operator J := Matrix.of fun i j =>
  (if d ≤ i.val then (if i = j then 1 else 0) - (if i.val-d = j.val then 1 else 0) else 0) +
  (if i.val+d ≤ J then (if i = j then 1 else 0) - (if i.val+d = j.val then 1 else 0) else 0)

theorem jump_symmetric (J d : ℕ) : (jump J d).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst i
    simp
  have pair (k l : Gap J) :
      (if d ≤ k.val then (0:ℝ) - (if k.val-d = l.val then 1 else 0) else 0) =
      (if l.val+d ≤ J then (0:ℝ) - (if l.val+d = k.val then 1 else 0) else 0) := by
    split_ifs <;> norm_num <;> omega
  simp only [conjTranspose_apply,jump,of_apply,star_trivial,ite_eq_right hij,ite_eq_right (Ne.symm hij)]
  rw [pair, pair i j,add_comm]

theorem read_sum (u : Line J) (p : ℕ) :
    (∑ j : Gap J, (if p = j.val then (1:ℝ) else 0) * u j) = read u p := by
  by_cases hp : p ≤ J
  · let i : Gap J := ⟨p,by omega⟩
    have e (j : Gap J) : p = j.val ↔ i = j := ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
    simp only [e,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _)]
    exact (read_at u hp).symm
  · have e (j : Gap J) : p ≠ j.val := by omega
    simp [e,read,hp]

theorem jump_apply (d : ℕ) (u : Line J) (i : Gap J) :
    (jump J d *ᵥ u) i = backward d u i.val + forward d u i.val := by
  simp only [mulVec,dotProduct,jump,of_apply,add_mul,Finset.sum_add_distrib]
  congr 1
  · unfold backward
    split
    · simp only [*,sub_mul,Finset.sum_sub_distrib,read_sum,read_val]
      simp
    · simp [*]
  · unfold forward
    split
    · simp only [*,sub_mul,Finset.sum_sub_distrib,read_sum,read_val]
      simp
    · simp [*]

theorem read_jump (d : ℕ) (u : Line J) {p : ℕ} (hp : p ≤ J) :
    read (jump J d *ᵥ u) p = backward d u p + forward d u p := by
  rw [read_at _ hp,jump_apply]

theorem read_add (u v : Line J) (p : ℕ) :
    read (u+v) p = read u p + read v p := by simp [read]; split <;> simp

theorem read_sub (u v : Line J) (p : ℕ) :
    read (u-v) p = read u p - read v p := by simp [read]; split <;> simp

theorem read_scale (u : Line J) (r : ℝ) (p : ℕ) :
    read (r • u) p = r * read u p := by simp [read]

theorem EvenLine.flip {u : Line J} (hu : EvenLine u) (d : ℕ) {p : ℕ} (hp : p ≤ J) :
    backward d u (J-p) = forward d u p := by
  unfold backward forward
  simp only [show d ≤ J-p ↔ p+d ≤ J by omega,hu p hp]
  split
  · rw [show J-p-d = J-(p+d) by omega,hu _ (by omega)]
  · rfl

theorem EvenLine.jump {u : Line J} (hu : EvenLine u) (d : ℕ) :
    EvenLine (PlaneWave.jump J d *ᵥ u) := by
  intro p hp
  rw [read_jump _ _ (Nat.sub_le _ _),read_jump _ _ hp,hu.flip _ hp,
    ← hu.flip _ (Nat.sub_le J p),Nat.sub_sub_self hp,add_comm]

end
end Theory.PlaneWave
