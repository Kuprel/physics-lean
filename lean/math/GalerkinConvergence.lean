import math.GalerkinUnitary

/-!
# Strong convergence of all the finite approximations

An arbitrary net of norm-bounded approximations satisfying each test
eventually has the same weak limit. Moving the observation time is
allowed. Equality in the limiting norm estimate upgrades convergence
to strong convergence, locally uniformly in time.
-/
namespace Theory.Galerkin
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped InnerProductSpace Uniformity

variable {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {B : ℝ → Module.End ℂ D}
  {s t : ℝ} {x : H} {l : Filter J} {v : J → ℝ → H}

structure Retains (B : ℝ → Module.End ℂ D) (s : ℝ) (x : H)
    (l : Filter J) (v : J → ℝ → H) : Prop where
  norm : ∀ i t, ‖v i t‖ ≤ ‖x‖
  initial : ∀ y : D, ∀ᶠ i in l, ⟪v i s,y.val⟫_ℂ = ⟪x,y.val⟫_ℂ
  tests : ∀ y : D, ∀ᶠ i in l, Tests B (v i) y

variable [CompleteSpace H] (p : System B) (h : Retains B s x l v)

include h in
theorem System.scalar (t : ℝ) (w : H) :
    Tendsto (fun i => ⟪v i t,w⟫_ℂ) l (𝓝 ⟪p.motion s x t,w⟫_ℂ) := by
  apply (Filter.tendsto_iff_ultrafilter _ _ _).mpr
  intro U g
  choose ψ b a using fun r => weak_limit U (norm_nonneg x) (fun i => h.norm i r)
  have q := pass p.toLaw (norm_nonneg x) h.norm
    (fun y => (h.tests y).filter_mono g) a
  have e : ψ s = x := by
    apply p.dense.eq_of_inner_left ℂ
    intro y hy
    exact tendsto_nhds_unique (a s y) (tendsto_const_nhds.congr'
      (((h.initial ⟨y,hy⟩).filter_mono g).mono (fun _ i => i.symm)))
  rw [← p.identify s q ⟨_,norm_nonneg x,b⟩ e]
  exact a t w

include h in
theorem System.moving {u : J → ℝ} (a : Tendsto u l (𝓝 t)) (y : D) :
    Tendsto (fun i => ⟪v i (u i),y.val⟫_ℂ) l (𝓝 ⟪p.motion s x t,y.val⟫_ℂ) := by
  obtain ⟨C,c⟩ := (isCompact_closedBall t 1).exists_bound_of_continuousOn
    (p.continuous y).continuousOn
  have e : Tendsto (fun i => ⟪v i (u i),y.val⟫_ℂ - ⟪v i t,y.val⟫_ℂ) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have r : Tendsto (fun i => ‖x‖*C*‖u i - t‖) l (𝓝 0) := by
      simpa using ((a.sub_const t).norm.const_mul (‖x‖*C))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds r
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [h.tests y,a.eventually (ball_mem_nhds _ one_pos)] with i hi hu
    exact lip (h.norm i) hi (norm_nonneg _) hu (fun r e => c r (ball_subset_closedBall e))
  simpa only [sub_add_cancel,zero_add] using e.add (p.scalar h t y.val)

include h in
theorem System.moving_strong {u : J → ℝ} (a : Tendsto u l (𝓝 t)) :
    Tendsto (fun i => v i (u i)) l (𝓝 (p.motion s x t)) := by
  let w := p.motion s x t
  have eq : ‖w‖ = ‖x‖ := p.norm _ _ _
  apply Metric.tendsto_nhds.mpr
  intro ε b
  obtain ⟨y,e⟩ := p.dense.denseRange_subtypeVal.exists_dist_lt w (half_pos b)
  change dist w y.val < ε/2 at e
  have j : Tendsto (fun i => ‖w‖^2 - 2*(⟪v i (u i),y.val⟫_ℂ).re + ‖y.val‖^2)
      l (𝓝 (dist w y.val ^ 2)) := by
    rw [dist_eq_norm_sub,norm_sub_sq (𝕜 := ℂ)]
    exact (tendsto_const_nhds.sub ((Complex.continuous_re.continuousAt.tendsto.comp
      (p.moving h a y)).const_mul 2)).add_const _
  filter_upwards [j.eventually (gt_mem_nhds (pow_lt_pow_left₀ e dist_nonneg
    (by norm_num : 2 ≠ 0)))] with i hi
  have f : dist (v i (u i)) y.val < ε/2 := by
    apply (sq_lt_sq₀ dist_nonneg (half_pos b).le).mp
    rw [dist_eq_norm_sub,norm_sub_sq (𝕜 := ℂ)]
    apply lt_of_le_of_lt _ hi
    exact add_le_add (sub_le_sub
      (pow_le_pow_left₀ (norm_nonneg _) ((h.norm i _).trans_eq eq.symm) _) le_rfl) le_rfl
  exact (dist_triangle_right _ _ y.val).trans_lt (by linarith only [f,e])

include h in
theorem System.uniform : TendstoLocallyUniformly v (p.motion s x) l := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro t
  have k : Retains B s x (l ×ˢ 𝓝 t) (fun i => v i.1) :=
    ⟨fun i => h.norm i.1,fun y => tendsto_fst.eventually (h.initial y),
      fun y => tendsto_fst.eventually (h.tests y)⟩
  have a := p.moving_strong (t := t) k tendsto_snd
  have b : Tendsto (fun i : J × ℝ => p.motion s x i.2) (l ×ˢ 𝓝 t) (𝓝 (p.motion s x t)) :=
    ((p.strong s x).tendsto t).comp tendsto_snd
  exact (b.prodMk_nhds a).mono_right (nhds_le_uniformity _)

include h in
theorem System.compact {T : Set ℝ} (a : IsCompact T) :
    TendstoUniformlyOn v (p.motion s x) l T :=
  (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact a).mp
    (p.uniform h).tendstoLocallyUniformlyOn

open scoped Classical in
theorem System.approximable (s : ℝ) (x : H) :
    ∃ f : Finset D → ℝ → H, Retains B s x atTop f ∧
      TendstoLocallyUniformly f (p.motion s x) atTop := by
  choose f b g using batch p.toLaw s x
  have e (y : D) : ∀ᶠ i : Finset D in atTop, y ∈ i := by
    filter_upwards [eventually_ge_atTop ({y} : Finset D)] with i hi
    exact hi (Finset.mem_singleton_self _)
  have r : Retains B s x atTop f :=
    ⟨b,fun y => (e y).mono fun i hi => (g i y hi).1,
      fun y => (e y).mono fun i hi => (g i y hi).2⟩
  exact ⟨f,r,p.uniform r⟩

end
end Theory.Galerkin
