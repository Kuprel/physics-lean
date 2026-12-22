import math.AdSRobin

/-!
# A reflecting but unstable extension

Take d = 3, ℓ = 0 and μ = −2. The variable u = tan ρ f obeys the
one-dimensional wave equation on a finite interval. Real Robin data have
zero skew boundary flux. A suitable Robin parameter gives eigenvalue −1.
-/
namespace Theory.AdSNormal.Robin
open Set Real MeasureTheory Filter
open scoped Topology
noncomputable section

variable {r : ℝ}

def coupling : ℝ := cosh (π/2) / sinh (π/2)

theorem mixed : Boundary coupling sinh := by
  have hs : 0 < sinh (π/2) := sinh_pos_iff.mpr (by positivity)
  refine ⟨sinh_zero, ?_⟩
  rw [(hasDerivAt_sinh _).deriv, coupling, div_mul_cancel₀ _ hs.ne']

end
end Theory.AdSNormal.Robin
