import math.CornerChamber
import physics.CornerSpectral

/-!
# The region left between the corner and weak coupling

A uniform lower bound on the height turns the chamber into a closed
set. Rational grids can be chosen to approach it from above and from
the right. This preserves the curved boundary condition.
-/
namespace Theory.SelfDualCorner
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSCharges Set Filter Topology Metric

def band (r Y : ℝ) :=
  {τ : ℂ | chamber τ ∧ r ≤ dist τ corner ∧ τ.im ≤ Y}

variable {τ : ℂ}

theorem compact_band (r Y : ℝ) : IsCompact (band r Y) := by
  have closed : IsClosed (band r Y) :=
    closed_chamber.inter ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le Complex.continuous_im continuous_const))
  apply (isCompact_closedBall (0:ℂ) (1/2+Y)).of_isClosed_subset closed
  intro z h
  rw [mem_closedBall,dist_zero_right]
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  rw [abs_of_nonneg h.1.2.1,abs_of_pos h.1.1]
  exact add_le_add h.1.2.2.1 h.2.2

theorem band_margin {r Y a : ℝ} {d : ℂ → ℝ}
    (cont : ContinuousOn d (band r Y)) (strict : ∀ z ∈ band r Y, d z < a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ band r Y, d z + ε < a := by
  by_cases h : (band r Y).Nonempty
  · obtain ⟨z,u,v⟩ := (compact_band r Y).exists_isMaxOn h cont
    have b := strict z u
    refine ⟨(a-d z)/2,by linarith,fun y hy => ?_⟩
    have t : d y ≤ d z := v hy
    linarith
  exact ⟨1,one_pos,fun y hy => (h ⟨y,hy⟩).elim⟩

end
end Theory.SelfDualCorner
