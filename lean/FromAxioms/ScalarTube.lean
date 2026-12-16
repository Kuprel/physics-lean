import FromAxioms.ThreePackets
import FromAxioms.PacketMoments
import FromAxioms.TubeGrowth

/-!
# Growth of the continuum three-packet continuation

Only the number of fields in the middle packet enters the polynomial
degree. The two exterior packets enter the constant through fixed moments.
-/
namespace FromAxioms.ScalarTube
open BulkState FieldProducts SlabMoments ThreePackets TubeGrowth
open TwoTimeLimit (height height_pos euclidean)
open ForwardShift (tick)
open BulkPackets (clock)
open BulkSymmetry (mirror)
open SmearFourth (Weak)
open ScalarTransfer (Model)
noncomputable section
variable {t d : ℝ} {ht : Weak t} (A : Model ht) (u m v : Packet) (p : 0 < d) (h : Fits m d)

theorem tail :
    Estimate (approx A (window ht m p h) u v) (SlabMoments.moment (window ht m p h) u v)
      m.length := by
  obtain ⟨C,M,c,a,b⟩ := PacketMoments.packet ht m
  let Q := state ht ((obs ht v ^ 2)^2) + state ht ((obs ht u ^ 2)^2)
  have l : 0 ≤ Q := add_nonneg (BulkState.positive ht _) (BulkState.positive ht _)
  refine ⟨1+Real.sqrt (C*Q),M,le_add_of_nonneg_right (Real.sqrt_nonneg _),a,
    fun k n s r hs hr => ?_⟩
  rw [match_cut _ _ _ _ _ _ _ hs hr,SlabMoments.moment,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,le_div_iff₀' (pow_pos (height_pos n) k)]
  refine (SlabCutoff.uniform ht (height_pos n) (obs ht m) (obs ht v) (obs ht u)
    k (SlabMoments.compose (tick (clock d)) (tick (clock r)))
    (SlabMoments.compose mirror (tick (clock s)))).trans ?_
  unfold SlabCutoff.factor
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (b (k+1) (by omega)) l)).trans ?_
  rw [mul_right_comm C,Real.sqrt_mul (by positivity)]
  push_cast
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.sqrt_nonneg _)

def continuation := SlabMoments.value A (window ht m p h) u v

theorem reconstruction :
    DifferentiableOn ℂ (continuation A u m v p h) HeatInsertions.tube ∧
    (∀ s r : ℝ, 0 < s → 0 < r →
      continuation A u m v p h (euclidean s r) = (ThreePackets.moment ht u m v d s r : ℂ)) ∧
    Growth (continuation A u m v p h) m.length := by
  obtain ⟨a,_,b⟩ := SlabMoments.reconstruction A (window ht m p h) u v
  exact ⟨a,fun s r hs hr => (b s r hs hr).trans (match_time ht u m v p h hs hr),
    polynomial (approximation _ _ _ _) (tail A u m v p h)⟩

end
end FromAxioms.ScalarTube
