import math.SignalLimit

/-!
# Wick factorization propagates through the ordered time tube

After resolving the real time in each slot, the fourth cumulant
vanishes on a horizontal real slice. Analytic uniqueness determines
its value for arbitrary ordered complex times, including Euclidean
times with unequal gaps.
-/
namespace Theory.SignalTube
open Filter Topology Complex
open SignalPairs (Index pair rate fourth)
open SignalLimit (focus)

open SectionDecay (Times Tests Profiles q)
open SharpAnalytic (tube)
open TimeGaps (Points positions gaps speed)

noncomputable section

theorem monotone {k : ℕ} {z : Points (k+1)} (h : z ∈ tube (k+1)) :
    StrictMono (fun i => -(z i).im) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
  have e : (gaps 0 z i.succ).im < 0 := h i.succ
  rw [TimeGaps.next_gap,sub_im] at e
  exact neg_lt_neg (sub_neg.mp e)

theorem selected {z : Points 4} (h : z ∈ tube 4) {i j : Index} (a : i < j) :
    pair z i j ∈ tube 2 := by
  have p : (z 0).im < 0 := by
    have e : (gaps 0 z 0).im < 0 := h 0
    rwa [TimeGaps.zero_gap,sub_zero] at e
  have m := monotone h
  intro l
  change (gaps 0 (pair z i j) l).im < 0
  fin_cases l
  · change (gaps 0 (pair z i j) 0).im < 0
    rw [TimeGaps.zero_gap,sub_zero]
    exact (neg_le_neg_iff.mp (m.monotone (Fin.zero_le i))).trans_lt p
  change (gaps 0 (pair z i j) (0 : Fin 1).succ).im < 0
  rw [TimeGaps.next_gap,sub_im]
  exact sub_neg.mpr (neg_lt_neg_iff.mp (m a))

theorem projection (i j : Index) :
    Differentiable ℂ (fun z : Points 4 => pair z i j) := by
  apply differentiable_pi.mpr
  intro l
  fin_cases l
  · exact differentiable_apply i
  exact differentiable_apply j

theorem focus_pair (s : Times 4) (F : Tests 4) (r : ℝ) (i j : Index) :
    pair (focus s F r) i j = focus (pair s i j) (pair F i j) r := by
  funext l
  fin_cases l <;> rfl

theorem restrict_pair (s : Times 4) (F : Tests 4) (i j : Index) :
    q (pair s i j) (pair F i j) = pair (q s F) i j := by
  funext l
  fin_cases l <;> rfl

end
end Theory.SignalTube
