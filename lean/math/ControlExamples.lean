import math.CompactDevices

/-!
# Closed and nonclosed operator families

Compact parameter spaces give closed images. In contrast, the
representation of the units of the real field by scalar multiplication
has a limit at zero which is not realized by any group element.
-/
namespace Theory.ControlExamples
open Set Filter Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem compact_parameters {G : Type*} [TopologicalSpace G] [CompactSpace G]
    {ρ : G → (V →L[ℝ] V)} (h : Continuous ρ) : IsClosed (range ρ) :=
  (isCompact_range h).isClosed

def scales : ℝˣ →* (ℝ →L[ℝ] ℝ) where
  toFun x := (x : ℝ) • (1 : ℝ →L[ℝ] ℝ)
  map_one' := by simp
  map_mul' u v := by apply ContinuousLinearMap.ext; intro x; simp [mul_assoc,mul_left_comm]

/-- Every positive gain is reachable continuously from the identity,
even though the complete family of gains is not closed. -/
theorem scales_joined {a : ℝ} (ha : 0 < a) :
    ∃ g : range scales, Joined (⟨1,1,map_one scales⟩ : range scales) g ∧ g.val 1 = a := by
  let k : ℝ → range scales := fun t =>
    ⟨Real.exp t • (1 : ℝ →L[ℝ] ℝ),Units.mk0 _ (Real.exp_pos t).ne',rfl⟩
  have cont : Continuous k :=
    (Real.continuous_exp.smul continuous_const).subtype_mk _
  have h : k 0 = ⟨1,1,map_one scales⟩ := by
    apply Subtype.ext
    simp [k]
  refine ⟨k (Real.log a),?_,by simp [k,Real.exp_log ha]⟩
  rw [← h]
  exact (PathConnectedSpace.joined 0 (Real.log a)).map cont

theorem scales_nonclosed : ¬ IsClosed (range scales) := by
  intro h
  have lim : Tendsto (fun x : ℝ => x • (1 : ℝ →L[ℝ] ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have cont : Continuous (fun x : ℝ => x • (1 : ℝ →L[ℝ] ℝ)) :=
      continuous_id.smul continuous_const
    have h0 := cont.tendsto (0 : ℝ)
    rw [zero_smul] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ x : ℝ in 𝓝[>] 0, x • (1 : ℝ →L[ℝ] ℝ) ∈ range scales := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact ⟨Units.mk0 x (ne_of_gt hx),rfl⟩
  obtain ⟨x,hx⟩ := h.mem_of_tendsto lim he
  apply x.ne_zero
  simpa [scales] using DFunLike.congr_fun hx 1

end
end Theory.ControlExamples
