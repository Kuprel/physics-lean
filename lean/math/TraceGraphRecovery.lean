import math.GraphRecovery
import math.TraceFullPair

/-!
# A convergence criterion on trace words

Only the values of the approximants and their adjoints on vacuum
words enter the hypothesis. The conclusion controls the full
orthogonal projections onto the graphs, including both domains.
-/
namespace Theory.MatrixOscillator.TraceCap
noncomputable section
set_option autoImplicit false
open DoubleCommutant Submodule Filter Topology
open RelativeGraph (vec)
open scoped InnerProductSpace

variable {n : ℕ} [NeZero n]

theorem normal_word (a : Letter n) (w : List (Letter n)) :
    vec (-particleState (flip a::w)) (particleState w) ∈
      (FieldGraph.graph particleState a)ᗮ := by
  rw [mem_orthogonal]
  intro z hz
  change ⟪z.ofLp.1,-particleState (flip a::w)⟫_ℂ + ⟪z.ofLp.2,particleState w⟫_ℂ = 0
  rw [inner_neg_right,(particle_core n).test a w hz,neg_add_cancel]

theorem criterion (a : Letter n) (A : ℝ → ParticleSpace n →L[ℂ] ParticleSpace n)
    (forward : ∀ w, Tendsto (fun t => A t (particleState w)) atTop
      (𝓝 (particleState (a::w))))
    (backward : ∀ w, Tendsto (fun t => (A t).adjoint (particleState w)) atTop
      (𝓝 (particleState (flip a::w)))) :
    GraphLimit.Approaches A (FieldGraph.graph particleState a) := by
  let G := FieldGraph.graph particleState a
  let S := StrongContractions.agreement atTop (GraphLimit.projector A) G.starProjection
  have hs : IsClosed (S : Set (Pair (ParticleSpace n))) :=
    StrongContractions.closed atTop (fun t => (GraphLimit.graph (A t)).norm_starProjection_apply_le)
      G.norm_starProjection_apply_le
  have on (w : List (Letter n)) : vec (particleState w) (particleState (a::w)) ∈ S := by
    let x := vec (particleState w) (particleState (a::w))
    change Tendsto (fun t => GraphLimit.projector A t x) atTop (𝓝 (G.starProjection x))
    have m : x ∈ G := FieldGraph.generator _ _ _
    rw [starProjection_eq_self_iff.mpr m]
    exact GraphLimit.limit_on A (forward w)
  have off (w : List (Letter n)) :
      vec (-particleState (flip a::w)) (particleState w) ∈ S := by
    let x := vec (-particleState (flip a::w)) (particleState w)
    change Tendsto (fun t => GraphLimit.projector A t x) atTop (𝓝 (G.starProjection x))
    have m : x ∈ Gᗮ := normal_word a w
    rw [(starProjection_apply_eq_zero_iff G).mpr m]
    exact GraphLimit.limit_normal A (backward w)
  intro z
  exact show z ∈ S from (full a S hs on off).symm ▸ mem_top

end
end Theory.MatrixOscillator.TraceCap
