import math.FiniteHolography
import math.InteriorCorrelations

/-! # Closed scalar reconstruction and tests for vacuity -/
namespace FiniteHolographyChecks
noncomputable section
set_option autoImplicit false
open Theory Theory.FiniteHolography Theory.MatrixOscillator Filter Topology

theorem all_ranks (n : ℕ) (d : 2 ≤ n) :
    letI : NeZero n := ⟨by omega⟩
    ExactAt n := finite_holography n d

theorem selected (n : ℕ) [NeZero n] :
    ∃! U : MatrixSpace n ≃ₗᵢ[ℂ] ParticleSpace n, Matches (measurements n) U :=
  (calibrated n).unique_unitary

theorem direct (n : ℕ) [NeZero n] (J : Current n) :
    Tendsto (response (measurements n) J) atTop (𝓝 (matrixZ J)) :=
  (calibrated n).source_limit J

theorem fingerprint :
    signal (n := 2) le_rfl (measurements 2) = 48 ∧
    signal (n := 3) (by decide) (measurements 3) = 128 := by
  rw [(calibrated 2).fourth,(calibrated 3).fourth]
  norm_num

theorem zero_fails (n : ℕ) [NeZero n] (h : 2 ≤ n) : ¬ Reads (0 : Data n) := by
  intro e
  apply e.nonzero h
  have t (a : Letter n) (w : List (Letter n)) : prepared (0 : Data n) (a::w) = 0 := by
    rw [prepared]
    have z : (fun y => channel (0 : Data n) a y (prepared (0 : Data n) w)) = 0 := by
      funext y
      simp [channel]
    rw [z]
    exact tendsto_const_nhds.limUnder_eq
  simp [signal,connected,FiniteHolography.moment,t]

#print axioms finite_holography
#print axioms all_ranks
#print axioms unique_data
#print axioms selected
#print axioms Reads.domain
#print axioms Reads.duality
#print axioms Reads.driven
#print axioms direct
#print axioms Reads.insertion
#print axioms distinguish
#print axioms zero_fails
#print axioms fingerprint

end
end FiniteHolographyChecks
