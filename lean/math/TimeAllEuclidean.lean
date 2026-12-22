import math.TimeOrdering
import math.TimeFlux
import math.SliceIntegral

/-!
# The same continuation recovers unrestricted Euclidean products

For each tuple of distinct times, sort the slots and move the first
time strictly above zero by a common translation. Evaluate the single
holomorphic moment there. The diagonals have measure zero. A uniform
moment estimate and rapid decrease allow overlapping supports and
arbitrary Schwartz tails.
-/
namespace Theory.TimeAllEuclidean
open Function MeasureTheory Filter Topology Finset Complex
open SectionDecay (Times Tests Profiles q budget tail)
open TimeGaps (Points)
open FiniteTube (axis)
open SharpAnalytic (tube)

noncomputable section
variable {k : ℕ} {t : ℝ}

def ordered (s : Times k) : Times k := fun i => s (Tuple.sort s i) + (‖s‖+1)

theorem member {s : Times k} (h : Injective s) : axis (ordered s) ∈ tube k := by
  apply TimeEuclidean.axis_mem
  · intro i
    have d := norm_le_pi_norm s (Tuple.sort s i)
    rw [Real.norm_eq_abs] at d
    unfold ordered
    linarith [(abs_le.mp d).1]
  have m := (Tuple.monotone_sort s).strictMono_of_injective (h.comp (Tuple.sort s).injective)
  intro i j a
  unfold ordered
  rw [add_lt_add_iff_right]
  exact m a

/-- Values on coincident times do not enter the integral. -/
def evaluate (W : Points k → Profiles k → ℂ) (F : Tests k) (s : Times k) :=
  W (axis (ordered s)) (q s F ∘ Tuple.sort s)

end
end Theory.TimeAllEuclidean
