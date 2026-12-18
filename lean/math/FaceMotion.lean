import math.CalibratedPair

/-!
# Control settings and the transfer of sharp outcomes

H027 is automatic for a measured affine response following a control.
H028 follows when the A11 actions are implemented
in the same calibrated coordinates. The proof of unique sharp outcomes
itself uses neither hypothesis.
-/
namespace Theory.FaceMotion
noncomputable section
open Set StateCount Reconstruction PairTables

variable {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Group G]
    (ρ : G →* (V →L[ℝ] V))

theorem continuous [FiniteDimensional ℝ V] {I W : Type*} [AddCommGroup W] [Module ℝ W]
    (S : Set W) (v : W → V) (q : I → V →ᵃ[ℝ] ℝ)
    (d : I → range ρ → Module.Dual ℝ W)
    (read : ∀ i u x, x ∈ S → d i u x = q i (u.val (v x))) :
    ∀ i x, x ∈ S → Continuous fun u => d i u x := by
  intro i x hx
  simp_rw [fun u => read i u x hx]
  exact (q i).continuous_of_finiteDimensional.comp
    (continuous_subtype_val.clm_apply continuous_const)
end
end Theory.FaceMotion
