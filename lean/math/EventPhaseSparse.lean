import math.EventPhaseDecision
import math.EventPhaseContrast

/-!
# Only the first and one later gap

The intervening gates are ordered, but their probabilities need
not be supplied. Bound every skipped phase by the last one. The
two-pair test is valid even for a freshly chosen normal probe at
each of the two selected gaps.
-/
namespace Theory.EventGeometry.Spherical.Radial.AxisSurvey
noncomputable section
open Real Set Orbital Optics

def firstTurn (p : Pairs) := turn p 0 / (2*π)
def upperSum (p : Pairs) (j : ℕ) := firstTurn p + j*(turn p j/(2*π))
def reject (p : Pairs) (j : ℕ) (t : ℝ) :=
  0 < excess t (firstTurn p) (upperSum p j) 1 (j+1:ℝ)

def twoGaps (p : Pairs) :=
  π/3 ≤ turn p 0 ∧ 1.499 < turn p 9 ∧ turn p 9 ≤ 0.482*π

private theorem opposite {t x y z : ℝ} (n : ℝ)
    (a : 0 ≤ t) (b : 0 ≤ x) (c : y ≤ z) : excess t x z 1 n ≤ excess t x y 1 n := by
  unfold excess
  exact sub_le_sub_right (add_le_add_right
    (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ 1+t)) n)
      (by positivity : 0 ≤ 2*(t*x))) _) _

namespace Recorded
variable {G : Exterior} {U : Factor G} {F : Flash G} {p : Pairs} {j : ℕ} {t : ℝ}
  (h : Recorded p U F 0)
include h

theorem growth : StrictMono (turn p) := by
  intro i k v
  rw [(h.reads i).1,(h.reads k).1]
  exact mul_lt_mul_of_pos_left ((U.counter F).gap_increases le_rfl v) F.omega_pos

theorem envelope (j : ℕ) : turns p (j+1) ≤ upperSum p j := by
  have c : ∑ i ∈ Finset.range j, turn p (i+1) ≤ ∑ _i ∈ Finset.range j, turn p j :=
    Finset.sum_le_sum fun _ b => h.growth.monotone (Finset.mem_range.mp b)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at c
  rw [turns,Finset.sum_range_succ',upperSum,firstTurn,← mul_div_assoc,← add_div,
    div_le_div_iff_of_pos_right (by positivity : 0 < 2*π)]
  linarith only [c]

theorem sparse (a : 0 ≤ t) (b : reject p j 1) (d : reject p j t) :
    t < spinRatio F := by
  have m := div_pos (h.phase_pos 0) (by positivity : 0 < 2*π)
  apply h.excludes (show 1 ≤ j+1 by omega)
  have e : turns p 1 = firstTurn p := by simp [turns,firstTurn]
  rw [rulesOut,e,Nat.cast_one,Nat.cast_succ]
  unfold reject at b d
  exact ⟨b.trans_le (opposite _ one_pos.le m.le (h.envelope _)),
    d.trans_le (opposite _ a m.le (h.envelope _))⟩

theorem pair_test (a : twoGaps p) :
    3.099 < spinRatio F ∧ spinRatio F < 3.2 ∧ Window U F 9 := by
  obtain ⟨l,w,u⟩ := a
  let x := firstTurn p
  have b : 1/6 ≤ x := by
    rw [show x = turn p 0/(2*π) from rfl,le_div_iff₀ (by positivity)]
    linarith only [l]
  have c : turn p 9/(2*π) ≤ 0.241 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [u]
  have m : x ≤ 0.241 :=
    (div_le_div_of_nonneg_right (h.growth.monotone (Nat.zero_le 9)) (by positivity)).trans c
  have g : upperSum p 9 ≤ x + 9*0.241 := by
    rw [upperSum,show ((9:ℕ):ℝ) = 9 by norm_num]
    exact add_le_add_right (mul_le_mul_of_nonneg_left c (by norm_num)) _
  have z := mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr m)
  have k : 3.099 < spinRatio F := by
    apply h.sparse (j:=9) (by norm_num)
    · apply lt_of_lt_of_le _ (opposite _ one_pos.le (by linarith only [b] : 0 ≤ x) g)
      norm_num [excess]
      linarith only [b,m,z]
    · apply lt_of_lt_of_le _ (opposite _ (by norm_num : (0:ℝ) ≤ 3.099)
        (by linarith only [b] : 0 ≤ x) g)
      norm_num [excess]
      linarith only [b,m,z]
  refine ⟨k,?_,h.window k (by decide) w⟩
  linarith only [h.below 9,pi_lt_d4,
    mul_lt_mul_of_pos_left w (by linarith only [k] : 0 < 1+spinRatio F)]

end Recorded
end
end Theory.EventGeometry.Spherical.Radial.AxisSurvey
