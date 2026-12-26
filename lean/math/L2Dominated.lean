import math.L2Orbit

/-!
# Strong convergence in L² from representatives

The representatives used for the pointwise limit may be chosen separately
for every index. This avoids taking an uncountable intersection of sets
of full measure. A bounded multiplier approaching one is a special case.
-/
namespace Theory.L2Dominated
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology

variable {P H ι : Type*} [MeasurableSpace P] {μ : Measure P}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {l : Filter ι} [l.IsCountablyGenerated]
  {V : ι → Lp H 2 μ} {v : Lp H 2 μ}

theorem limit {F : ι → P → H} {f : P → H} {b : P → ℝ}
    (rep : ∀ i, ⇑(V i) =ᵐ[μ] F i) (target : ⇑v =ᵐ[μ] f)
    (bound : ∀ i, ∀ᵐ p ∂μ, ‖F i p - f p‖ ≤ b p) (hb : MemLp b 2 μ)
    (conv : ∀ᵐ p ∂μ, Tendsto (fun i => F i p) l (𝓝 (f p))) :
    Tendsto V l (𝓝 v) := by
  let g (i : ι) (p : P) := ‖F i p - f p‖^2
  have eq (i : ι) : ‖V i - v‖^2 = ∫ p, g i p ∂μ := by
    rw [L2Orbit.norm_square]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (V i) v, rep i, target] with p e h k
    rw [e, Pi.sub_apply, h, k]
  have mg (i : ι) : AEStronglyMeasurable (g i) μ :=
    ((((Lp.memLp _).ae_eq (rep i)).aestronglyMeasurable.sub
      ((Lp.memLp _).ae_eq target).aestronglyMeasurable).norm.pow 2)
  have hs : Tendsto (fun i => ‖V i - v‖^2) l (𝓝 0) := by
    simp_rw [eq]
    rw [← integral_zero P ℝ (μ := μ)]
    refine tendsto_integral_filter_of_dominated_convergence (f := fun _ => (0 : ℝ))
      (fun p => ‖b p‖^2) (Eventually.of_forall mg) (Eventually.of_forall fun i => ?_)
      ((memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).mp hb) ?_
    · filter_upwards [bound i] with p hp
      unfold g
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hp.trans (le_abs_self _)) 2
    · filter_upwards [conv] with p hp
      simpa [g] using ((hp.sub_const (f p)).norm.pow 2)
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

theorem multiplier {r : ι → P → ℂ} {f : P → H}
    (rep : ∀ i, ∀ᵐ p ∂μ, V i p = r i p • f p) (target : ⇑v =ᵐ[μ] f)
    (bound : ∀ i p, ‖r i p‖ ≤ 1) (conv : ∀ p, Tendsto (fun i => r i p) l (𝓝 1)) :
    Tendsto V l (𝓝 v) := by
  have mem : MemLp f 2 μ := (Lp.memLp _).ae_eq target
  refine limit (F := fun i p => r i p • f p) rep target (fun i => ?_)
    (mem.norm.add mem.norm) (ae_of_all μ fun p => ?_)
  · refine ae_of_all μ fun p => (norm_sub_le _ _).trans ?_
    rw [norm_smul]
    exact add_le_add_left (mul_le_of_le_one_left (norm_nonneg _) (bound i p)) _
  · simpa using (conv p).smul_const (f p)

end
end Theory.L2Dominated
