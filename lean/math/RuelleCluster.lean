import math.RuelleTranslation

/-!
# A vacuum cluster argument

The vectors killed asymptotically by a bounded operator along a ray and
all its translates form a closed invariant subspace. Unless the operator
kills the vacuum, that entire subspace is orthogonal to the vacuum.
This suffices for addition of spectral points without a mass gap.
-/
namespace Theory.Ruelle.World
open Filter Set Submodule ContinuousLinearMap
open scoped InnerProductSpace Topology
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (W : World H)
  (p : ℝ → Event) (A : Op H)

def escape : Submodule ℂ H where
  carrier := {x | ∀ y, Tendsto (fun t => A (W.U (p t + y) x)) atTop (𝓝 0)}
  zero_mem' := by simp
  add_mem' := by
    intro x z hx hz y
    simpa only [map_add, add_zero] using (hx y).add (hz y)
  smul_mem' := by
    intro c x hx y
    simpa only [map_smul, smul_zero] using (hx y).const_smul c

theorem escape_closed : IsClosed (W.escape p A : Set H) := by
  apply isClosed_of_closure_subset
  intro x hx y
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨z,hz,d⟩ := Metric.mem_closure_iff.mp hx (ε / (2 * (‖A‖ + 1))) (by positivity)
  have hd := (lt_div_iff₀ (by positivity : 0 < 2 * (‖A‖ + 1))).mp d
  filter_upwards [Metric.tendsto_nhds.mp (hz y) (ε/2) (half_pos hε)] with t ht
  have he := A.le_opNorm (W.U (p t+y) x - W.U (p t+y) z)
  rw [map_sub, ← dist_eq_norm, ← dist_eq_norm, (W.U _).isometry.dist_eq] at he
  apply (dist_triangle _ (A (W.U (p t+y) z)) _).trans_lt
  nlinarith [dist_nonneg (x := x) (y := z)]

theorem escape_shift {x : H} (hx : x ∈ W.escape p A) (a : Event) :
    W.U a x ∈ W.escape p A := by
  intro y
  simpa only [W.add] using hx (y+a)

variable [CompleteSpace H]

theorem orthogonal_vacuum (h : A W.Ω ≠ 0) {x : H} (hx : x ∈ W.escape p A) :
    ⟪W.Ω, x⟫_ℂ = 0 := by
  let S := W.escape p A
  let : CompleteSpace S := (W.escape_closed p A).completeSpace_coe
  let : S.HasOrthogonalProjection := .ofCompleteSpace S
  have hm : S.starProjection W.Ω ∈ S := (S.orthogonalProjectionOnto W.Ω).property
  have hu : ∀ L, W.D.T L (S.starProjection W.Ω) = S.starProjection W.Ω := by
    intro L
    obtain ⟨a,rfl⟩ := W.frame.surjective L
    symm
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (W.escape_shift p A hm a)
    intro z hz
    change ⟪W.Ω - W.U a (S.starProjection W.Ω), z⟫_ℂ = 0
    rw [← (W.U (-a)).inner_map_map, map_sub, vacuum, cancel]
    exact S.starProjection_inner_eq_zero _ _ (W.escape_shift p A hz (-a))
  obtain ⟨c,hc⟩ := W.unique _ hu
  have he := hm 0
  simp only [hc, map_smul, vacuum] at he
  have hz : c • A W.Ω = 0 := tendsto_nhds_unique tendsto_const_nhds he
  have hz' := (smul_eq_zero.mp hz).resolve_right h
  simpa only [hc, hz', zero_smul, sub_zero] using S.starProjection_inner_eq_zero W.Ω x hx

theorem cluster (B : Op H) (ha : A W.Ω ≠ 0) (hb : B W.Ω ≠ 0)
    (hc : ∀ y, Separated (fun _ => A) (fun t => W.shift (p t + y) (adjoint B))) :
    ∃ a : Event, A (W.U a (B W.Ω)) ≠ 0 := by
  by_contra! hz
  have hx : adjoint B (B W.Ω) ∈ W.escape p A := by
    intro y
    apply ((Rapid.act (hc y) (show Tame (fun t => W.U (p t+y) (B W.Ω)) from
      by simpa [Tame] using (Tame.const (B W.Ω)))).vanish).congr'
    filter_upwards with t
    simp only [bracket, sub_apply, mul_apply_eq_comp, hz, map_zero, sub_zero, shift_eval,
      cancel]
  have e := W.orthogonal_vacuum p A ha hx
  rw [adjoint_inner_right, inner_self_eq_zero] at e
  exact hb e

end
end Theory.Ruelle.World
