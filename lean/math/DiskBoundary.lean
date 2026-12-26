import math.LLMEquations

/-!
# The two boundary limits of the disk

Keep the positive-height limit distinct from the value of the integral
at y = 0. The vertical limit gives half occupation on the rim and
binary data everywhere else. A tilted approach can give other values.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false
open Real Filter Topology MeasureTheory Metric

theorem boundary_off {x : ℂ} (h : ‖x‖ ≠ 1) :
    Tendsto (extend black x) (𝓝[>] (0:ℝ)) (𝓝 (black x)) := by
  let F (y : ℝ) := 1/2 - delta x y / (2 * gap x y)
  have hd : delta x 0 ≠ 0 := by
    unfold delta
    have := norm_nonneg x
    rcases h.lt_or_gt with lt | gt
    · exact ne_of_lt (by nlinarith)
    · exact ne_of_gt (by nlinarith)
  have hg : gap x 0 = |delta x 0| := by simp [gap, Real.sqrt_sq_eq_abs]
  have g : gap x 0 ≠ 0 := hg ▸ abs_ne_zero.mpr hd
  have c : ContinuousAt F 0 := by
    have d : Continuous (delta x) := by unfold delta; fun_prop
    have k : Continuous (gap x) := by unfold gap; fun_prop
    unfold F
    fun_prop (disch := exact mul_ne_zero two_ne_zero g)
  have e : F 0 = black x := by
    simp only [F, hg, black, Set.indicator, mem_ball, dist_zero_right, Pi.one_apply]
    rcases h.lt_or_gt with lt | gt
    · have a : delta x 0 < 0 := by unfold delta; nlinarith [norm_nonneg x]
      rw [abs_of_neg a, ite_eq_left lt]
      field_simp
      ring
    · have a : 0 < delta x 0 := by unfold delta; nlinarith
      rw [abs_of_pos a, ite_eq_right gt.not_gt]
      field_simp
      ring
  rw [← e]
  exact c.continuousWithinAt.tendsto.congr'
    (mem_of_superset self_mem_nhdsWithin fun _ hy => (disk_exact x hy).symm)

def rimValue (t : ℝ) := 1/2 - t / (2*√(t^2+4))

theorem rim_formula (x : ℂ) {y : ℝ} (hy : 0 < y) :
    extend black x y = rimValue (delta x y / y) := by
  have h : (delta x y / y)^2 + 4 = ((delta x y)^2 + 4*y^2)/y^2 := by field_simp
  rw [disk_exact x hy, rimValue, h, Real.sqrt_div (by positivity), Real.sqrt_sq hy.le, gap]
  field_simp

theorem approach {z : ℝ → ℂ} {t : ℝ}
    (h : Tendsto (fun y => delta (z y) y / y) (𝓝[>] (0:ℝ)) (𝓝 t)) :
    Tendsto (fun y => extend black (z y) y) (𝓝[>] (0:ℝ)) (𝓝 (rimValue t)) := by
  have c : Continuous rimValue := by unfold rimValue; fun_prop (disch := intros; positivity)
  refine ((c.tendsto t).comp h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (rim_formula _ hy).symm

theorem boundary_rim {x : ℂ} (h : ‖x‖ = 1) :
    Tendsto (extend black x) (𝓝[>] (0:ℝ)) (𝓝 (1/2)) := by
  have q : Tendsto (fun y => delta x y / y) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    simp [delta, h, sq, hy.ne']
  simpa [rimValue] using approach (z := fun _ => x) q

theorem disk_boundary_ae : boundaryValue (surface black) =ᵐ[volume] black := by
  have h : ∀ᵐ z : ℂ, z ∉ sphere 0 1 := ae_iff.mpr (by
    simpa only [not_not, Set.ofPred_mem_eq] using Measure.addHaar_sphere (volume : Measure ℂ) 0 1)
  filter_upwards [h] with z hz
  exact (boundary_off (x := z) (by simpa using hz)).limUnder_eq

end
end Theory.Droplet
