import math.EventPhaseTotals

/-!
# Excluding an interval of candidate photon rates with finite data

For fixed observations, the necessary quadratic is concave in the
unknown ratio. Two failed endpoint tests exclude every value between
them. There is a simple sufficient trigger using just four gaps.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey
noncomputable section
open Real Set Orbital Optics

def rulesOut (p : Pairs) (k n : ℕ) (t : ℝ) :=
  0 < excess 1 (turns p k) (turns p n) k n ∧
  0 < excess t (turns p k) (turns p n) k n

def four (p : Pairs) := 3/16 ≤ turns p 1 ∧ turns p 4 ≤ 0.908

private theorem concave {t u x y k n : ℝ} (a : 1 < u) (b : u ≤ t)
    (l : 0 ≤ x) (w : x ≤ y) (m : 0 < excess 1 x y k n)
    (z : 0 < excess t x y k n) : 0 < excess u x y k n := by
  have c := sub_pos.mpr a
  have v := sub_nonneg.mpr b
  have j := mul_nonneg (mul_nonneg (mul_nonneg c.le v) l)
    (show 0 ≤ 2*y-x by linarith only [l,w])
  apply pos_of_mul_pos_right _ (sub_nonneg.mpr (a.le.trans b))
  have d := mul_pos c z
  have e := mul_nonneg v m.le
  unfold excess at *
  linarith only [d,e,mul_nonneg (sub_nonneg.mpr (a.le.trans b)) j]

private theorem replace_data {t x y : ℝ} (p : 0 < t) (v : t ≤ 3.099)
    (l : 3/16 ≤ x) (u : x ≤ y) (h : y ≤ 0.908) :
    excess t (3/16) 0.908 1 4 ≤ excess t x y 1 4 := by
  have a := mul_le_mul_of_nonneg_left l p.le
  have b := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1+t)
  have c : 0 ≤ 4-(1+t)*0.908 := by linarith
  have d : 0 ≤ 1-x := by linarith
  unfold excess
  exact sub_le_sub (add_le_add (pow_le_pow_left₀ (by positivity) a 2)
    (mul_le_mul (mul_le_mul_of_nonneg_left a (by norm_num)) (sub_le_sub_left b 4) c
      (by have : 0 < x := by linarith
          positivity)))
    (pow_le_pow_left₀ d (sub_le_sub_left l 1) 2)

namespace Recorded
variable {G : Exterior} {U : Factor G} {F : Flash G} {p : Pairs} {k n : ℕ}
  (h : Recorded p U F 0)
include h

theorem phase_pos (j : ℕ) : 0 < turn p j := by
  rw [(h.reads j).1,Receiver.gap_eq]
  exact mul_pos F.omega_pos ((U.counter F).interval_pos (lap_nonneg le_rfl j))

theorem adds : StrictMono (turns p) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [turns,turns,Finset.sum_range_succ,div_lt_div_iff_of_pos_right (by positivity : 0 < 2*π)]
  exact lt_add_of_pos_right _ (h.phase_pos i)

theorem excludes {t : ℝ} (a : k ≤ n) (b : rulesOut p k n t) : t < spinRatio F := by
  have l : 0 ≤ turns p k := by
    simpa [turns] using h.adds.monotone (Nat.zero_le k)
  by_contra! m
  exact (h.joint k n).not_gt (concave (faster F) m l (h.adds.monotone a) b.1 b.2)

theorem four_pass (a : four p) : rulesOut p 1 4 3.099 := by
  have b := h.adds.monotone (show 1 ≤ (4:ℕ) by decide)
  rw [rulesOut,Nat.cast_one,show ((4:ℕ):ℝ) = 4 by norm_num]
  constructor
  · exact lt_of_lt_of_le (by norm_num [excess]) (replace_data (t:=1) one_pos (by norm_num) a.1 b a.2)
  · exact lt_of_lt_of_le (by norm_num [excess])
      (replace_data (t:=3.099) (by norm_num) le_rfl a.1 b a.2)

theorem four_bound (a : four p) : 3.099 < spinRatio F :=
  h.excludes (by decide : 1 ≤ (4:ℕ)) (h.four_pass a)

end Recorded
end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey
