import math.EuclideanWordSublattices

/-!
# Checks for sublattices and connected free energies

The index-six examples distinguish two shears with the same diagonal. The count
also tests a square and a prime, with the free energy specialized to t = 1.
-/
open Theory.EuclideanWord Theory.EuclideanWord.Strings
open Filter Topology
open scoped Nat Real

example : (lat 2 1 3).index = 6 := index_lat (by decide) 1 3
example : ((4, -1) : ℤ × ℤ) ∈ lat 2 1 3 := mem_lat.mpr ⟨2, -1, by norm_num⟩
example : lat 2 1 3 ≠ lat 2 2 3 := fun e =>
  (by decide : (1 : Fin 3) ≠ 2) (lat_offset_unique (by decide : 2 ≠ (0 : ℕ)) e)

example : Nat.card {H : AddSubgroup (ℤ × ℤ) // H.index = 1} = 1 := by
  rw [card_sublattices (by decide : 0 < 1)]
  decide

example : Nat.card {H : AddSubgroup (ℤ × ℤ) // H.index = 4} = 7 := by
  rw [card_sublattices (by decide : 0 < 4)]
  decide

example : Nat.card {H : AddSubgroup (ℤ × ℤ) // H.index = 5} = 6 := by
  rw [card_sublattices (by decide : 0 < 5)]
  decide

example : Nat.card {H : AddSubgroup (ℤ × ℤ) // H.index = 6} = 12 := by
  rw [card_sublattices (by decide : 0 < 6)]
  decide

example : Tendsto (fun N => Real.log (torusZSU N 1)) atTop
    (𝓝 (2 * ∑' n : ℕ+, (Nat.card {H : AddSubgroup (ℤ × ℤ) // H.index = (n : ℕ)} : ℝ) /
      ((n : ℕ) : ℝ) * Real.exp (-(1 / 2)) ^ (n : ℕ))) :=
  torusZSU_sublattices one_pos

#print axioms Strings.index_axes
#print axioms Strings.mem_lat
#print axioms Strings.horizontal_lat
#print axioms Strings.vertical_lat
#print axioms Strings.index_lat
#print axioms Strings.exists_lat
#print axioms Strings.lat_offset_unique
#print axioms Strings.hermite_bijective
#print axioms Strings.card_sublattices
#print axioms Strings.torusZSU_sublattices
#print axioms Strings.torusZ_sublattices
