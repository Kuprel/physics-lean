import math.DropletMomentFit

/-!
# Exact atomic laws through rank six

The required exponents are 0 to N−2 and N. The missing exponent
corresponds to the zero charge-one vector. Each list of positive
masses works simultaneously for every permitted reading at that
rank, with every gain equal to one.
-/
namespace Theory.Droplet.MomentFit
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.DropletProbe

variable {s : Finset (ℕ × ℕ)}

set_option maxHeartbeats 1600000 in
theorem all2 (h : allowed 2 s) : fits 2 s := by
  have a0 := atom (a := 1/3) (x := 1) (by norm_num) (by norm_num)
  have a1 := atom (a := 5/12) (x := 2) (by norm_num) (by norm_num)
  refine all_readings ((a0.add a1)) ?_ h
  intro k hk ne
  interval_cases k <;> first | exact (ne rfl).elim | norm_num [column, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 1600000 in
theorem all3 (h : allowed 3 s) : fits 3 s := by
  have a0 := atom (a := 3/5) (x := 1/3) (by norm_num) (by norm_num)
  have a1 := atom (a := 16/135) (x := 3) (by norm_num) (by norm_num)
  have a2 := atom (a := 1/45) (x := 5) (by norm_num) (by norm_num)
  refine all_readings (((a0.add a1).add a2)) ?_ h
  intro k hk ne
  interval_cases k <;> first | exact (ne rfl).elim | norm_num [column, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 1600000 in
theorem all4 (h : allowed 4 s) : fits 4 s := by
  have a0 := atom (a := 386/525) (x := 1/2) (by norm_num) (by norm_num)
  have a1 := atom (a := 3/200) (x := 3) (by norm_num) (by norm_num)
  have a2 := atom (a := 43/896) (x := 4) (by norm_num) (by norm_num)
  have a3 := atom (a := 49/19200) (x := 8) (by norm_num) (by norm_num)
  refine all_readings ((((a0.add a1).add a2).add a3)) ?_ h
  intro k hk ne
  interval_cases k <;> first | exact (ne rfl).elim | norm_num [column, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 1600000 in
theorem all5 (h : allowed 5 s) : fits 5 s := by
  have a0 := atom (a := 704/1125) (x := 1/2) (by norm_num) (by norm_num)
  have a1 := atom (a := 37/450) (x := 1) (by norm_num) (by norm_num)
  have a2 := atom (a := 329/3000) (x := 2) (by norm_num) (by norm_num)
  have a3 := atom (a := 839/56250) (x := 5) (by norm_num) (by norm_num)
  have a4 := atom (a := 157/225000) (x := 10) (by norm_num) (by norm_num)
  refine all_readings (((((a0.add a1).add a2).add a3).add a4)) ?_ h
  intro k hk ne
  interval_cases k <;> first | exact (ne rfl).elim | norm_num [column, Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 1600000 in
theorem all6 (h : allowed 6 s) : fits 6 s := by
  have a0 := atom (a := 46550962890625/117751117118229) (x := 1/50) (by norm_num) (by norm_num)
  have a1 := atom (a := 13301/9840768) (x := 1) (by norm_num) (by norm_num)
  have a2 := atom (a := 16532543/54860085) (x := 3/2) (by norm_num) (by norm_num)
  have a3 := atom (a := 4261342625/27296985024) (x := 8/5) (by norm_num) (by norm_num)
  have a4 := atom (a := 36377125/12714623712) (x := 39/5) (by norm_num) (by norm_num)
  have a5 := atom (a := 531206933/4053752749440) (x := 9) (by norm_num) (by norm_num)
  refine all_readings ((((((a0.add a1).add a2).add a3).add a4).add a5)) ?_ h
  intro k hk ne
  interval_cases k <;> first | exact (ne rfl).elim | norm_num [column, Finset.sum_range_succ, Nat.factorial]

theorem small {N : ℕ} (lo : 2 ≤ N) (hi : N ≤ 6) (h : allowed N s) : fits N s := by
  interval_cases N
  · exact all2 h
  · exact all3 h
  · exact all4 h
  · exact all5 h
  exact all6 h

end
end Theory.Droplet.MomentFit
