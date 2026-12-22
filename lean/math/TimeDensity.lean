import math.TimeSeparable
import math.SignalLimit

/-!
# Equality of the real time word space and the analytic sector

Test against an arbitrary vector orthogonal to the word space. The
vanishing boundary propagates into the half-plane. Resolving the test
times at one fixed depth then gives the whole tube by uniqueness.
-/
namespace Theory.TimeDensity
open Filter Topology Complex Set

open SectionDecay (Tests Times Profiles q)
open SharpAnalytic (tube)
open FiniteTube (axis)
open scoped InnerProductSpace
noncomputable section

theorem test {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S : Submodule ℂ E} (c : IsClosed (S : Set E)) {x : E}
    (h : ∀ y ∈ Sᗮ, ⟪y,x⟫_ℂ = 0) : x ∈ S := by
  have b : x ∈ Sᗮᗮ := h
  rw [Submodule.orthogonal_orthogonal_eq_closure] at b
  change x ∈ closure (S : Set E) at b
  rwa [c.closure_eq] at b

end
end Theory.TimeDensity
