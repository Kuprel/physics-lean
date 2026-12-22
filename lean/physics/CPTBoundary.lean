import math.CPTBoundary
import physics.CPTJost

/-! # Distributional boundary values of the analytic CPT identity -/
namespace Theory.CPT
open Complex Filter Topology MeasureTheory
open scoped ContDiff
noncomputable section

variable {n : ℕ} {A : Type*}

namespace Boundary
variable {s : A → Spin} {K : Kernel A} {M : Word A → ℂ}
  (B : Boundary s K M)
include B

theorem at_depth (w : Fin n → Letter A) {ε : ℝ} (he : 0 < ε) :
    smear K (reflectedSlots w) ε = wordPhase s (List.ofFn w) * smear K w ε := by
  unfold smear
  rw [← substitute,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [test_reflect,interchange,show label (reflectedSlots w) = rev (label w) by rfl,
    B.analytic_cpt (label w) _ (B.tube x he)]
  rw [wordPhase,List.map_ofFn]
  exact mul_left_comm _ _ _

theorem cpt (w : Word A) : M (reflected w) = wordPhase s w * M w := by
  have h := B.limit (reflectedSlots w.get)
  rw [reflect_word,List.ofFn_get] at h
  have k := B.limit w.get
  rw [List.ofFn_get] at k
  apply tendsto_nhds_unique_of_eventuallyEq h (k.const_mul (wordPhase s w))
  filter_upwards [self_mem_nhdsWithin] with ε he
  simpa only [List.ofFn_get] using B.at_depth w.get (show 0 < ε from he)

end Boundary
end
end Theory.CPT
