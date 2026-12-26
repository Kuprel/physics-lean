import math.GalerkinProducts

/-!
# Stability of weak test equations without invariance of the test domain

Uniform vector bounds extend convergence from the dense domain to
the completed space. This allows the right side of the derivative
formula to be tested against the integrated vector.
-/
namespace Theory.Galerkin
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped InnerProductSpace

variable {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {A : J → ℝ → Module.End ℂ D} {B : ℝ → D → H}
  {l : Filter J} {M : ℝ} {v : J → ℝ → H} {ψ : ℝ → H}

theorem dense_test {u : J → H} (m : 0 ≤ M) (b : ∀ i, ‖u i‖ ≤ M)
    (d : Dense (D : Set H))
    (h : ∀ y : D, Tendsto (fun i => ⟪u i,y.val⟫_ℂ) l (𝓝 0)) (w : H) :
    Tendsto (fun i => ⟪u i,w⟫_ℂ) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_order.mpr
  constructor
  · exact fun _ k => Eventually.of_forall fun _ => k.trans_le (norm_nonneg _)
  intro ε e
  obtain ⟨y,p⟩ := d.denseRange_subtypeVal.exists_dist_lt w
    (by positivity : 0 < (ε/2)/(M+1))
  have q : Tendsto (fun i => ‖⟪u i,y.val⟫_ℂ‖) l (𝓝 0) := by simpa using (h y).norm
  change dist w y.val < _ at p
  rw [dist_eq_norm_sub,lt_div_iff₀ (by positivity : 0 < M+1)] at p
  filter_upwards [q.eventually (gt_mem_nhds (half_pos e))] with i k
  have g := (norm_inner_le_norm (𝕜 := ℂ) (u i) (w-y.val)).trans
    (mul_le_mul_of_nonneg_right (b i) (norm_nonneg _))
  rw [inner_sub_right] at g
  linarith only [k,g,p,norm_nonneg (w-y.val),norm_sub_norm_le ⟪u i,w⟫_ℂ ⟪u i,y.val⟫_ℂ]

variable (j : Joint l A B) (m : 0 ≤ M) (b : ∀ i t, ‖v i t‖ ≤ M)
  (h : ∀ i, Weak (A i) (v i))
include j m b h

theorem Joint.motion_test (t : ℝ) (y : D) :
    Tendsto (fun i : J × ℝ => ⟪v i.1 i.2,y.val⟫_ℂ - ⟪v i.1 t,y.val⟫_ℂ)
      (l ×ˢ 𝓝 t) (𝓝 0) := by
  let C := ‖B t y‖+1
  obtain ⟨p,hp,q,hq,k⟩ := eventually_prod_iff.mp
    ((j t y).norm.eventually (gt_mem_nhds (show ‖B t y‖ < C by simp [C])))
  obtain ⟨δ,d,u⟩ := Metric.mem_nhds_iff.mp hq
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun i : J × ℝ => M*C*‖i.2-t‖)
  · filter_upwards [tendsto_fst.eventually hp,tendsto_snd.eventually (ball_mem_nhds _ d)]
      with i hi e
    refine (convex_ball t δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (h i.1 y x).hasDerivWithinAt) ?_ (mem_ball_self d) e
    exact fun x hx => (norm_inner_le_norm _ _).trans
      (mul_le_mul (b i.1 x) (k hi (u hx)).le (norm_nonneg _) m)
  simpa using ((tendsto_snd (f := l) (g := 𝓝 t)).sub_const t).norm.const_mul (M*C)

theorem Joint.motion_pair (d : Dense (D : Set H)) (t : ℝ) (w : H) :
    Tendsto (fun i : J × ℝ => ⟪v i.1 i.2,w⟫_ℂ - ⟪v i.1 t,w⟫_ℂ)
      (l ×ˢ 𝓝 t) (𝓝 0) := by
  have k (i : J × ℝ) : ‖v i.1 i.2 - v i.1 t‖ ≤ M+M :=
    (norm_sub_le _ _).trans (add_le_add (b _ _) (b _ _))
  simp only [← inner_sub_left]
  apply dense_test (add_nonneg m m) k d _ w
  exact fun y => by simpa only [inner_sub_left] using j.motion_test m b h t y

theorem Joint.pass [l.NeBot] (d : Dense (D : Set H))
    (a : ∀ t (w : H), Tendsto (fun i => ⟪v i t,w⟫_ℂ) l (𝓝 ⟪ψ t,w⟫_ℂ)) :
    Equation B ψ := by
  intro y t
  refine limit_derivative (fun i => h i y) (fun r => a r y.val) ?_
  have q : Tendsto (fun i : J × ℝ => ⟪v i.1 i.2,B t y⟫_ℂ) (l ×ˢ 𝓝 t)
      (𝓝 ⟪ψ t,B t y⟫_ℂ) := by
    simpa only [Function.comp_def,sub_add_cancel,zero_add] using
      (j.motion_pair m b h d t (B t y)).add ((a t (B t y)).comp tendsto_fst)
  have r : Tendsto (fun i : J × ℝ => ⟪v i.1 i.2,(A i.1 i.2 y).val - B t y⟫_ℂ)
      (l ×ˢ 𝓝 t) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun i => (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (b i.1 i.2) (norm_nonneg _))) ?_
    simpa using ((j t y).sub_const (B t y)).norm.const_mul M
  simpa only [inner_sub_right,sub_add_cancel,zero_add] using r.add q

end
end Theory.Galerkin
