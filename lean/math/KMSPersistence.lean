import math.KMSSmoothing

/-!
# Persistence of the KMS condition

The two real-time limits need only be pointwise with continuous limits.
First take an average over a short time window. The two smoothed edges
converge uniformly on compact sets by dominated convergence. Apply the
strip estimate twice, first at fixed window and then as the window shrinks.
-/
namespace Theory.KMSLimit
open ModularStrip Filter Topology Set MeasureTheory
noncomputable section

variable {f g : ℝ → ℂ} {u : ℕ → ℝ → ℂ} {B h : ℝ}

theorem smoothed_limit (hh : 0 < h) (hu : ∀ n, Continuous (u n)) (hf : Continuous f)
    (hb : ∀ n t, ‖u n t‖ ≤ B) (hp : ∀ t, Tendsto (fun n => u n t) atTop (𝓝 (f t))) :
    Locally (fun n => window h (u n)) (window h f) := by
  intro R
  let K := Icc (-R) (R+h)
  have hK : IsCompact K := isCompact_Icc
  let d := fun n x => ‖f x - u n x‖
  have hd (n : ℕ) : Continuous (d n) := (hf.sub (hu n)).norm
  have ht : Tendsto (fun n => ∫ x in K, d n x) atTop (𝓝 0) := by
    have e := tendsto_integral_of_dominated_convergence (μ := volume.restrict K)
      (F := d) (f := fun _ => (0:ℝ)) (fun _ => B+B)
      (fun n => (hd n).aestronglyMeasurable) (integrableOn_const hK.measure_lt_top.ne)
      (fun n => ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (show 0 ≤ d n x from norm_nonneg _)]
        exact (norm_sub_le _ _).trans (add_le_add (le_of_tendsto (hp x).norm
          (Eventually.of_forall fun k => hb k x)) (hb n x)))
      (ae_of_all _ fun x => by simpa [d] using ((hp x).const_sub (f x)).norm)
    simpa using e
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [(ht.const_mul h⁻¹).eventually (gt_mem_nhds (by simpa using he :
    h⁻¹*0 < ε))] with n hn
  intro t ht'
  refine lt_of_le_of_lt ?_ hn
  rw [dist_eq_norm,window,window,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [intervalIntegral.integral_comp_add_left, intervalIntegral.integral_comp_add_left,
    add_zero,← intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
      ((hu n).intervalIntegrable _ _), intervalIntegral.integral_of_le (by linarith)]
  refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_set
    ((hd n).continuousOn.integrableOn_compact hK) (ae_of_all _ fun x => norm_nonneg _) ?_)
  exact ae_of_all _ fun x hx =>
    ⟨ht'.1.trans hx.1.le,hx.2.trans (add_le_add_left ht'.2 _)⟩

def width (m : ℕ) := 1/((m:ℝ)+1)
theorem width_pos (m : ℕ) : 0 < width m := by unfold width; positivity

theorem recover (hf : Continuous f) : Locally (fun m => window (width m) f) f := by
  intro R
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  have hu := (isCompact_Icc (a := -R) (b := R+1)).uniformContinuousOn_of_continuous
    hf.continuousOn
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hu (ε/2) (half_pos he)
  have hw : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hw.eventually (gt_mem_nhds (lt_min hδ one_pos))] with m hm
  intro t ht
  have hh := width_pos m
  have e : ‖∫ x in (0:ℝ)..width m, f t - f (t+x)‖ ≤ ε/2 * |width m - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le hh.le] at hx
    have hx0 := hx.1
    have hxm := hx.2
    have h1 := ht.1
    have h2 := ht.2
    rw [← dist_eq_norm]
    apply le_of_lt
    apply hd t ⟨h1,by linarith⟩ (t+x) ⟨by linarith,by linarith [(lt_min_iff.mp hm).2]⟩
    rw [Real.dist_eq,sub_add_cancel_left,abs_neg,abs_of_pos hx0]
    exact hxm.trans_lt (lt_min_iff.mp hm).1
  rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((show Continuous (fun x => f (t+x)) from
        hf.comp (continuous_const.add continuous_id)).intervalIntegrable _ _),
    intervalIntegral.integral_const,sub_zero,abs_of_pos hh] at e
  have b := mul_le_mul_of_nonneg_left e (show 0 ≤ (width m)⁻¹ by positivity)
  rw [← Real.norm_of_nonneg (by positivity : 0 ≤ (width m)⁻¹),← norm_smul,smul_sub,
    inv_smul_smul₀ hh.ne',Real.norm_of_nonneg (by positivity),mul_comm (ε/2),inv_mul_cancel_left₀ hh.ne'] at b
  rw [dist_eq_norm]
  exact lt_of_le_of_lt b (half_lt_self he)

theorem persistence {F : ℕ → ℂ → ℂ} (hF : ∀ n, Regular (F n))
    (b : ∀ n z, z ∈ strip → ‖F n z‖ ≤ B)
    (hf : Continuous f) (hg : Continuous g)
    (l : ∀ t, Tendsto (fun n => F n (edge t)) atTop (𝓝 (f t)))
    (r : ∀ t, Tendsto (fun n => F n (1+edge t)) atTop (𝓝 (g t))) :
    Boundary f g := by
  have cl (n) : Continuous fun t => F n (edge t) :=
    (hF n).cont.comp_continuous (by unfold edge; fun_prop) left_mem
  have cr (n) : Continuous fun t => F n (1+edge t) :=
    (hF n).cont.comp_continuous (by unfold edge; fun_prop) right_mem
  have a (m : ℕ) : ∃ V, Regular V ∧ (∀ z ∈ strip, ‖V z‖ ≤ B) ∧
      (∀ t, V (edge t) = window (width m) f t) ∧
      (∀ t, V (1+edge t) = window (width m) g t) := by
    have hp := width_pos m
    refine local_limit (F := fun n => smooth (width m) (F n))
      (fun n => smooth_regular hp (hF n)) (fun n => smooth_bound hp (b n)) ?_ ?_
    · simp_rw [smooth_left]
      exact smoothed_limit hp cl hf (fun n t => b n _ (left_mem t)) l
    · simp_rw [smooth_right]
      exact smoothed_limit hp cr hg (fun n t => b n _ (right_mem t)) r
  choose V hv bv lv rv using a
  obtain ⟨W,hW,_,hl,hr⟩ := local_limit (f := f) (g := g) hv bv
    (by simp_rw [lv]; exact recover hf) (by simp_rw [rv]; exact recover hg)
  exact ⟨W,hW,hl,hr⟩

end
end Theory.KMSLimit
