import math.ThermalPacking

/-!
# Filling an integer energy deficit

Move the highest occupied level in one nonempty copy. The new level is
still the unique highest one. Once the deficit is known, this operation
is injective and preserves the required parity.
-/
namespace Theory.ThermalCircle.Exact
noncomputable section
set_option autoImplicit false
open Finset

def peak (s : Modes) := s.sup id
def move (d : ℕ) (s : Modes) := insert (peak s+d) (s.erase (peak s))

variable {s t : Modes} {d n : ℕ}
theorem occupied (hs : s.Nonempty) : peak s ∈ s := by
  simpa [peak] using s.sup_mem_of_nonempty (f := id) hs

theorem largest {i : ℕ} (hi : i ∈ s) : i ≤ peak s :=
  Finset.le_sup (f := id) hi

theorem fresh (s : Modes) (d : ℕ) : peak s+d ∉ s.erase (peak s) := by
  intro h
  obtain ⟨a,b⟩ := mem_erase.mp h
  have := largest b
  omega

theorem top (s : Modes) (d : ℕ) : peak (move d s) = peak s+d := by
  apply le_antisymm _ (largest (mem_insert_self ..))
  apply Finset.sup_le
  intro i hi
  rcases mem_insert.mp hi with rfl|e
  · exact le_rfl
  exact (largest (mem_of_mem_erase e)).trans (Nat.le_add_right _ _)

theorem undo (hs : s.Nonempty) (ht : t.Nonempty) (h : move d s = move d t) : s = t := by
  have a := congrArg peak h
  rw [top,top] at a
  have e := Nat.add_right_cancel a
  have a' := congrArg (fun u => u.erase (peak u)) h
  simp only [top] at a'
  rw [move,move,erase_insert (fresh s d),erase_insert (fresh t d)] at a'
  have r := congrArg (insert (peak s)) a'
  rw [insert_erase (occupied hs),e,insert_erase (occupied ht)] at r
  exact r

theorem moved_card (hs : s.Nonempty) (d : ℕ) : (move d s).card = s.card := by
  rw [move,card_insert_of_notMem (fresh _ _),card_erase_add_one (occupied hs)]

theorem moved_cost (hs : s.Nonempty) (d : ℕ) : cost (move d s) = cost s + d := by
  rw [cost,cost,moved_card hs,move,sum_insert (fresh _ _),
    ←add_sum_erase s (fun i => i) (occupied hs)]
  omega

abbrev Lane (n : ℕ) := Fin n → Modes
def Valid (v : Lane n) := ∀ i, (v i).Nonempty ∧ Even (v i).card
def total (v : Lane n) := ∑ i, cost (v i)
def boost (j : Fin n) (d : ℕ) (v : Lane n) : Lane n :=
  fun i => if i = j then move d (v i) else v i

variable {x y : Lane n} {j : Fin n}

theorem boosted (hx : Valid x) (j : Fin n) (d : ℕ) : Valid (boost j d x) := by
  intro i
  unfold boost
  split_ifs
  · exact ⟨⟨_,mem_insert_self ..⟩,(moved_card (hx i).1 d).symm ▸ (hx i).2⟩
  exact hx i

theorem spent (hx : Valid x) (j : Fin n) (d : ℕ) :
    total (boost j d x) = total x+d := by
  have e (i) : cost (boost j d x i) = cost (x i) + if i = j then d else 0 := by
    by_cases hi : i = j <;> simp [boost,hi,moved_cost (hx j).1]
  simp [total,e,sum_add_distrib]

theorem unboost (hx : Valid x) (hy : Valid y) (h : boost j d x = boost j d y) : x = y := by
  funext i
  have a := congrFun h i
  by_cases hi : i = j
  · exact undo (d := d) (hx i).1 (hy i).1 (by simpa only [boost,ite_eq_left hi] using a)
  simpa [boost,hi] using a

end
end Theory.ThermalCircle.Exact
