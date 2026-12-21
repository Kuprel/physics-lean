import math.GalerkinCompletion

/-!
# Strong convergence to dynamics on a completed test domain

Once the limiting problem is well posed, any convergent approximation
of the generator suffices. No uniform analytic estimate on this second
family is needed.
-/
namespace Theory.Galerkin
noncomputable section
set_option autoImplicit false
open Filter Set Topology
open scoped InnerProductSpace Uniformity

variable {J H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {A : J → ℝ → Module.End ℂ D} {B : ℝ → D → H}
  {l : Filter J} {s t : ℝ} {v : J → ℝ → H} {x : H}

theorem recover_norm {f : J → H} {y : H} (b : ∀ i, ‖f i‖ ≤ ‖y‖)
    (a : Tendsto (fun i => ⟪f i,y⟫_ℂ) l (𝓝 ⟪y,y⟫_ℂ)) : Tendsto f l (𝓝 y) := by
  have d : Tendsto (fun i => ‖y‖^2 - 2*(⟪f i,y⟫_ℂ).re + ‖y‖^2) l (𝓝 0) := by
    have u : ‖y‖^2 - 2*(⟪y,y⟫_ℂ).re + ‖y‖^2 = 0 := by
      simpa only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] using!
        (norm_sub_sq (𝕜 := ℂ) y y).symm
    rw [← u]
    exact (tendsto_const_nhds.sub ((Complex.continuous_re.continuousAt.tendsto.comp
      a).const_mul 2)).add_const _
  apply Metric.tendsto_nhds.mpr
  intro ε e
  filter_upwards [d.eventually (gt_mem_nhds (pow_pos e 2))] with i hi
  apply (sq_lt_sq₀ dist_nonneg e.le).mp
  rw [dist_eq_norm_sub,norm_sub_sq (𝕜 := ℂ)]
  apply lt_of_le_of_lt _ hi
  exact add_le_add (sub_le_sub
    (pow_le_pow_left₀ (norm_nonneg _) (b i) _) le_rfl) le_rfl

namespace CompleteLaw
variable (p : CompleteLaw B)

theorem strong (s : ℝ) (x : H) : Continuous (fun t => p.evolve s t x) := by
  rw [continuous_iff_continuousAt]
  intro t
  let f := p.motion s x
  have b (i : ℝ) : ‖f i - f t‖ ≤ ‖x‖+‖x‖ :=
    (norm_sub_le _ _).trans (add_le_add (p.short _ _ _) (p.short _ _ _))
  have a (y : D) : Tendsto (fun i => ⟪f i - f t,y.val⟫_ℂ) (𝓝 t) (𝓝 0) := by
    simp only [inner_sub_left]
    simpa [f] using ((p.solves s x y t).continuousAt.tendsto.sub_const ⟪f t,y.val⟫_ℂ)
  have z := dense_test (by positivity) b p.dense a (f t)
  change Tendsto f (𝓝 t) (𝓝 (f t))
  apply recover_norm (fun i => (p.short s x i).trans_eq (p.norm s x t).symm)
  simpa only [inner_sub_left,sub_add_cancel,zero_add] using z.add_const ⟪f t,f t⟫_ℂ

variable [CompleteSpace H] (j : Joint l A B) (h : Varying A s x v)
include j h

theorem scalar (t : ℝ) (w : H) :
    Tendsto (fun i => ⟪v i t,w⟫_ℂ) l (𝓝 ⟪p.motion s x t,w⟫_ℂ) := by
  apply (Filter.tendsto_iff_ultrafilter _ _ _).mpr
  intro U g
  choose ψ b a using fun r => weak_limit U (norm_nonneg x) (fun i => h.short i r)
  have q : Joint U A B := fun t z => (j t z).mono_left (prod_mono_left _ g)
  have d := q.pass (norm_nonneg x) h.short h.solves p.dense a
  have e : ψ s = x := by
    apply ext_inner_right ℂ
    intro z
    exact tendsto_nhds_unique (a s z) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun i => congrArg (fun w => ⟪w,z⟫_ℂ) (h.initial i).symm))
  rw [← p.identify s d ⟨_,norm_nonneg x,b⟩ e]
  exact a t w

theorem joint_motion (t : ℝ) :
    Tendsto (fun i : J × ℝ => v i.1 i.2) (l ×ˢ 𝓝 t) (𝓝 (p.motion s x t)) := by
  apply recover_norm (f := fun i : J × ℝ => v i.1 i.2) (fun i => (h.short i.1 i.2).trans_eq (p.norm s x t).symm)
  have k := j.motion_pair (norm_nonneg x) h.short h.solves p.dense t (p.motion s x t)
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using
    k.add ((p.scalar j h t (p.motion s x t)).comp tendsto_fst)

theorem uniform : TendstoLocallyUniformly v (p.motion s x) l := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro r
  have b : Tendsto (fun i : J × ℝ => p.motion s x i.2) (l ×ˢ 𝓝 r) (𝓝 (p.motion s x r)) :=
    ((p.strong s x).tendsto r).comp tendsto_snd
  exact (b.prodMk_nhds (p.joint_motion j h r)).mono_right (nhds_le_uniformity _)

theorem compact {T : Set ℝ} (a : IsCompact T) :
    TendstoUniformlyOn v (p.motion s x) l T :=
  (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact a).mp
    (p.uniform j h).tendstoLocallyUniformlyOn

end CompleteLaw
end
end Theory.Galerkin
