import math.SignalLaw
import math.TimeShift

/-!
# Scalar analytic continuation of translated products

Give the tests different simultaneous time translations, with velocities
increasing in their order in the word. The vacuum matrix element is
the real boundary of an integral throughout a complex half-plane.
-/
namespace Theory.SignalEdge
open Filter Topology MeasureTheory Complex
open SignalLaw (Law point)
open TimeGaps (line positions speed gaps)
open SectionDecay (Times Tests q tail)
open TimeShift (tests)
open SharpAnalytic (tube)

open scoped InnerProductSpace
noncomputable section
variable {k : ℕ} {t : ℝ}

def motion (F : Tests k) (x : ℝ) := tests (x • speed) F

theorem member (r : Times k) {z : ℂ} (p : z.im < 0) : line r z ∈ tube k := by
  rw [← TimeGaps.re_im]
  exact TimeGaps.below _ (neg_pos.mpr p)

theorem growth (r : Times k) (z : ℂ) {R : ℝ} (h : ‖z‖ ≤ R) :
    1+‖gaps 0 (line r z)‖ ≤ (3+2*‖@speed k‖*R) * (1+‖r‖) := by
  have a : 0 ≤ R := (norm_nonneg z).trans h
  have b : ‖line r z‖ ≤ ‖r‖+‖@speed k‖*R := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [line]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_real,norm_real]
    exact add_le_add (norm_le_pi_norm r i) (mul_le_mul (norm_le_pi_norm speed i) h
      (norm_nonneg z) (norm_nonneg _))
  linarith only [TimePlane.norm_gaps (line r z),b,norm_nonneg r,
    mul_nonneg (mul_nonneg (norm_nonneg (@speed k)) a) (norm_nonneg r)]

theorem motion_cont (F : Tests k) : Continuous (motion F) :=
  (TimeShift.test_cont F).comp (continuous_id.smul continuous_const)

end
end Theory.SignalEdge
