import math.SliceTube
import math.ComplexClock

/-!
# Moving the split in a sharp correlation

The reflected vector gives a holomorphic functional. Equality of
two splittings follows from the ordinary Euclidean state by uniqueness.
The estimate allows an arbitrary complex time in the central gap,
including every real time.
-/
namespace Theory.SliceSplit
open SliceChain SliceTube

open HeatWords (domain)
open FiniteTube (axis)

open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {ι : Type} [Fintype ι] {t : ℝ}

def flip : (ι → ℂ) →L⋆[ℂ] (ι → ℂ) := -(starL ℂ).toContinuousLinearMap

theorem flip_apply (z : ι → ℂ) (i : ι) : flip z i = -conj (z i) := rfl

theorem flip_axis (s : ι → ℝ) : flip (axis s) = axis s := by
  funext i
  simp [flip_apply,axis]

theorem flip_im (z : ι → ℂ) (i : ι) : (flip z i).im = (z i).im := by
  simp [flip_apply]

theorem flip_norm (z : ι → ℂ) : ‖flip z‖ = ‖z‖ := by
  change ‖-star z‖ = _
  rw [norm_neg,norm_star]

theorem flip_mem {z : ι → ℂ} (h : z ∈ domain ι) : flip z ∈ domain ι := by
  intro i
  change (flip z i).im < 0
  rw [flip_im]
  exact h i

end
end Theory.SliceSplit
