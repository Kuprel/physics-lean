import math.SliceChain
import math.VectorTube
import math.FiniteIdentity

/-!
# Holomorphic sharp-field vectors

The Hilbert-space limit is independent of the constants used to
bound the profiles. At positive imaginary depths it agrees with the
vector of the corresponding product of Euclidean time slices.
-/
namespace Theory.SliceTube
open Filter Topology SliceChain

open HeatWords (domain)
open TwoTimeLimit (height height_pos height_ge)
open FiniteTube (axis)
open scoped InnerProductSpace
noncomputable section
variable {ι : Type} [Fintype ι] {t : ℝ}
omit [Fintype ι] in
theorem radius (w : Word ι) : ∃ R : ℝ, Sized R w := by
  induction w with
  | nil => exact ⟨0,by simp [Sized]⟩
  | cons a w ih =>
    obtain ⟨R,b⟩ := ih
    refine ⟨max ‖SliceSections.sectionAt 0 a.2‖ R,fun i h => ?_⟩
    rcases List.mem_cons.mp h with e|m
    · subst i
      exact le_max_left _ _
    exact (show ‖SliceSections.sectionAt 0 i.2‖ ≤ R from b i m).trans (le_max_right _ _)

omit [Fintype ι] in
theorem axis_mem {s : ι → ℝ} (hs : ∀ i, 0 < s i) : axis s ∈ domain ι := by
  intro i
  change (axis s i).im < 0
  simpa [axis] using hs i

theorem identity {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {W U : (ι → ℂ) → E} (a : DifferentiableOn ℂ W (domain ι))
    (b : DifferentiableOn ℂ U (domain ι))
    (e : ∀ s : ι → ℝ, (∀ i, 0 < s i) → W (axis s) = U (axis s)) :
    Set.EqOn W U (domain ι) := by
  intro z p
  apply ext_inner_left ℂ
  intro x
  exact FiniteIdentity.identity ((innerSL ℂ x).differentiable.comp_differentiableOn a)
    ((innerSL ℂ x).differentiable.comp_differentiableOn b)
    (fun s hs => congrArg (innerSL ℂ x) (e s hs)) p

end
end Theory.SliceTube
