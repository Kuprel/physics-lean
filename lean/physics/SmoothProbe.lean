import math.SmoothProbe
import physics.LocalFieldState

/-!
# A fixed smooth displacement for the negative fourth cumulant

Take a compactly supported product of two ordinary smooth bump
functions. The observable pairs the lattice field against the
discrete massive operator applied to this fixed displacement.
-/
namespace Theory.SmoothProbe
open QuarticLattice MassiveGreen PlateauProbe Finset MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal
noncomputable section
variable {n : ℕ}

variable {K : ℝ≥0}

open LocalFieldState
open QuarticTori (sizes)
open SchwingerLimit Filter Topology

theorem mean_zero {t : ℝ} (ht : 0 ≤ t) : state ht observable = 0 := by
  have e : eval t observable = fun _ => 0 := by
    funext n
    have h : GaussianVertex.Centered (free n) := QuarticLattice.centered n 1
    have a := (model n).centered (probe n 1 (field n)) h t
    simp only [QuarticGibbs.Grid.moment,pow_one] at a
    exact a
  have p := LocalFieldState.tendsto ht observable
  rw [e] at p
  exact tendsto_nhds_unique p tendsto_const_nhds

/-- Connected response at a fixed smooth profile, with no selection
of a different subsequence for different correlations. -/
theorem strict :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, ∀ ht : 0 < t, t ≤ δ →
      state ht.le observable = 0 ∧
      state ht.le (observable^4) - 3 * (state ht.le (observable^2))^2 ≤ -12*t ∧ -12*t < 0 := by
  obtain ⟨δ,hδ,r⟩ := BoundedInteraction.uniform (show (0:ℝ) < 2 by norm_num)
  refine ⟨δ,hδ,fun t ht hu => ⟨mean_zero ht.le,?_,mul_neg_of_neg_of_pos (by norm_num) ht⟩⟩
  apply le_of_tendsto ((LocalFieldState.tendsto ht.le (observable^4)).sub
    (((LocalFieldState.tendsto ht.le (observable^2)).pow 2).const_mul 3))
  exact Eventually.of_forall (fun n => r le_rfl (LocalFieldState.area n)
    (fun i => bounded i) (overlap n) ht hu)

end
end Theory.SmoothProbe
