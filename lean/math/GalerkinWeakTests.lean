import math.GalerkinWindows

/-!
# Testing a bounded weak solution on moving vectors

No norm continuity assumption on the solution is needed. Difference
quotients act on the strongly differentiable argument of the pairing.
-/
namespace Theory.Galerkin
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped InnerProductSpace

variable {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {B : ℝ → D → H} {ψ : ℝ → H} {t : ℝ}

theorem Equation.continuous_pair (h : Equation B ψ) (b : Bounded ψ)
    (d : Dense (D : Set H)) (w : H) : Continuous (fun s => ⟪ψ s,w⟫_ℂ) := by
  obtain ⟨M,m,u⟩ := b
  refine continuous_iff_continuousAt.mpr fun r => ?_
  have g (y : D) : Tendsto (fun s => ⟪ψ s - ψ r,y.val⟫_ℂ) (𝓝 r) (𝓝 0) := by
    simp only [inner_sub_left]
    simpa using (h y r).continuousAt.tendsto.sub_const ⟪ψ r,y.val⟫_ℂ
  have v (s : ℝ) : ‖ψ s - ψ r‖ ≤ M + M := (norm_sub_le _ _).trans (add_le_add (u s) (u r))
  simpa only [ContinuousAt,inner_sub_left,sub_add_cancel,zero_add] using
    (dense_test (add_nonneg m m) v d g w).add_const ⟪ψ r,w⟫_ℂ

theorem Equation.joint_pair (h : Equation B ψ) (b : Bounded ψ)
    (d : Dense (D : Set H)) {g : Filter J} {f : J → ℝ} (u : Tendsto f g (𝓝 t))
    {z : J → H} {w : H} (v : Tendsto z g (𝓝 w)) :
    Tendsto (fun i => ⟪ψ (f i),z i⟫_ℂ) g (𝓝 ⟪ψ t,w⟫_ℂ) := by
  have a := ((h.continuous_pair b d w).tendsto t).comp u
  obtain ⟨M,_,q⟩ := b
  have j : Tendsto (fun i => ⟪ψ (f i),z i - w⟫_ℂ) g (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun i => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (q _) (norm_nonneg _))) (by
        simpa using (v.sub_const w).norm.const_mul M)
  simpa only [Function.comp_def,inner_sub_right,sub_add_cancel,zero_add] using j.add a

theorem Equation.dual_derivative (h : Equation B ψ) (b : Bounded ψ)
    (d : Dense (D : Set H)) {z : ℝ → H} {w : H} (v : HasDerivAt z w t)
    {c : ℂ} (a : HasDerivAt (fun s => ⟪ψ s,z t⟫_ℂ) c t) :
    HasDerivAt (fun s => ⟪ψ s,z s⟫_ℂ) (⟪ψ t,w⟫_ℂ + c) t := by
  have u : Tendsto (fun r => t+r) (𝓝[≠] (0:ℝ)) (𝓝 t) := by
    have r : Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [id_eq,add_zero] using r.const_add t
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  refine ((h.joint_pair b d u v.tendsto_slope_zero).add a.tendsto_slope_zero).congr fun r => ?_
  rw [← Complex.coe_smul (r⁻¹) (z (t+r) - z t),inner_smul_right,← Complex.real_smul,inner_sub_right,
    ← smul_add,sub_add_sub_cancel]

end
end Theory.Galerkin
