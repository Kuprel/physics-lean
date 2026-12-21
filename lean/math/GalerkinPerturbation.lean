import math.GalerkinUnitary

/-!
# Joint convergence of weak equations for moving generators

It suffices that the generators converge strongly on each fixed test
as the parameter tends to its limit and the time tends to any time.
No control on operator norms is used.
-/
namespace Theory.Galerkin
noncomputable section
set_option autoImplicit false
open Filter Topology Set Metric
open scoped InnerProductSpace

variable {J H : Type} {l : Filter J} {t M : ℝ}

theorem limit_derivative [l.NeBot] {v d : J → ℝ → ℂ} {f : ℝ → ℂ} {y : ℂ}
    (h : ∀ i u, HasDerivAt (v i) (d i u) u)
    (a : ∀ u, Tendsto (fun i => v i u) l (𝓝 (f u)))
    (b : Tendsto (fun z : J × ℝ => d z.1 z.2) (l ×ˢ 𝓝 t) (𝓝 y)) :
    HasDerivAt f y t := by
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε e
  obtain ⟨p,hp,q,hq,g⟩ := eventually_prod_iff.mp (b.eventually (ball_mem_nhds _ e))
  obtain ⟨δ,w,u⟩ := Metric.mem_nhds_iff.mp hq
  filter_upwards [ball_mem_nhds t w] with s hs
  apply le_of_tendsto (((a s).sub (a t)).sub_const ((s-t) • y)).norm
  filter_upwards [hp] with i hi
  have r (v' : ℝ) : HasDerivAt (fun x => v i x - (x-t) • y) (d i v'-y) v' := by
    simpa only [one_smul,Pi.sub_def] using
      (h i v').sub (((hasDerivAt_id' v').sub_const t).smul_const y)
  have c (x : ℝ) (m : x ∈ ball t δ) : ‖d i x - y‖ ≤ ε := by
    simpa only [dist_eq_norm] using (Metric.mem_ball.mp (g hi (u m))).le
  have k := (convex_ball t δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (r x).hasDerivWithinAt) c (mem_ball_self w) hs
  rw [sub_self,zero_smul,sub_zero,sub_right_comm] at k
  exact k

variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {B : ℝ → Module.End ℂ D}
  {A : J → ℝ → Module.End ℂ D} {v : J → ℝ → H} {ψ : ℝ → H}

def Approaches (l : Filter J) (A : J → ℝ → Module.End ℂ D)
    (B : ℝ → Module.End ℂ D) : Prop :=
  ∀ t : ℝ, ∀ y : D, Tendsto (fun i : J × ℝ => (A i.1 i.2 y).val)
    (l ×ˢ 𝓝 t) (𝓝 (B t y).val)

theorem moving_test (m : 0 ≤ M) (b : ∀ i t, ‖v i t‖ ≤ M) (h : ∀ i, Weak (A i) (v i))
    (g : Approaches l A B) (t : ℝ) (y : D) :
    Tendsto (fun i : J × ℝ => ⟪v i.1 i.2,y.val⟫_ℂ - ⟪v i.1 t,y.val⟫_ℂ)
      (l ×ˢ 𝓝 t) (𝓝 0) := by
  let C := ‖(B t y).val‖+1
  obtain ⟨p,hp,q,hq,k⟩ := eventually_prod_iff.mp
    ((g t y).norm.eventually (gt_mem_nhds (show ‖(B t y).val‖ < C by simp [C])))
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

theorem changing_tests [l.NeBot] (m : 0 ≤ M) (b : ∀ i t, ‖v i t‖ ≤ M)
    (h : ∀ i, Weak (A i) (v i)) (g : Approaches l A B)
    (a : ∀ t (w : H), Tendsto (fun i => ⟪v i t,w⟫_ℂ) l (𝓝 ⟪ψ t,w⟫_ℂ)) :
    Weak B ψ := by
  intro y t
  refine limit_derivative (fun i => h i y) (fun r => a r y.val) ?_
  have q : Tendsto (fun i : J × ℝ => ⟪v i.1 i.2,(B t y).val⟫_ℂ) (l ×ˢ 𝓝 t)
      (𝓝 ⟪ψ t,(B t y).val⟫_ℂ) := by
    simpa only [Function.comp_def,sub_add_cancel,zero_add] using
      (moving_test m b h g t (B t y)).add ((a t (B t y).val).comp tendsto_fst)
  have r : Tendsto (fun i : J × ℝ => ⟪v i.1 i.2,(A i.1 i.2 y).val - (B t y).val⟫_ℂ)
      (l ×ˢ 𝓝 t) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun i => (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (b i.1 i.2) (norm_nonneg _))) ?_
    simpa using ((g t y).sub_const (B t y).val).norm.const_mul M
  simpa only [inner_sub_right,sub_add_cancel,zero_add] using r.add q

end
end Theory.Galerkin
