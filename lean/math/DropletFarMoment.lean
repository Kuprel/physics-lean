import math.DropletMultipole

/-!
# Reading holomorphic moments in the far field

The rescaled k-th horizontal derivative on the vertical axis is a
damped moment. The multiplier lies in [0,1] and tends to one.
Only the corresponding absolute moment is needed for convergence.
-/
namespace Theory.Droplet.Multipole
noncomputable section
set_option autoImplicit false
open MeasureTheory Complex Filter Topology

def damping (k : ℕ) (y : ℝ) (z : ℂ) := (y^2 / (‖z‖^2 + y^2))^(k+2)

theorem damping_bounds (k : ℕ) {y : ℝ} (hy : 0 < y) (z : ℂ) :
    0 ≤ damping k y z ∧ damping k y z ≤ 1 := by
  unfold damping
  exact ⟨by positivity,pow_le_one₀ (by positivity)
    ((div_le_one (by positivity)).mpr (le_add_of_nonneg_left (by positivity)))⟩

theorem axis_value (k : ℕ) (y : ℝ) (z : ℂ) :
    ((y:ℂ)^2)^(k+1) * values k 0 0 y z = (damping k y z:ℂ) * z^k := by
  have p : offset (0-z.re) (0-z.im) = z := by simp [offset,add_comm,Complex.re_add_im]
  have e : den (0-z.re) (0-z.im) y = ‖z‖^2+y^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp [den,sq]
  rw [values,jet,ray,base,e,p,damping]
  push_cast
  generalize (‖z‖:ℂ)^2 + (y:ℂ)^2 = s
  rw [div_pow,div_pow,pow_add _ k 2]
  simp only [div_eq_mul_inv,← inv_pow]
  ring

variable {f : ℂ → ℂ} {y : ℝ}

theorem axis_formula (hf : Integrable f) (k : ℕ) (hy : 0 < y) :
    reading (surface f) k y = ∫ z : ℂ, (damping k y z:ℂ) * (z^k*f z) := by
  rw [reading,formula hf _ _ _ hy,layer,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [← mul_assoc,axis_value,mul_assoc]

theorem damping_limit (k : ℕ) (z : ℂ) :
    Tendsto (fun y => damping k y z) atTop (𝓝 1) := by
  have p : Tendsto (fun y : ℝ => ‖z‖^2 / y^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have r := ((p.add_const 1).inv₀ (by norm_num)).pow (k+2)
  rw [zero_add,inv_one,one_pow] at r
  apply r.congr'
  filter_upwards [eventually_gt_atTop 0] with y hy
  unfold damping
  congr 1
  rw [← div_self (by positivity : y^2 ≠ 0),← add_div,inv_div]

theorem limit (hf : Integrable f) (k : ℕ) (hm : Integrable (fun z : ℂ => z^k*f z)) :
    Tendsto (reading (surface f) k) atTop (𝓝 (∫ z : ℂ, z^k*f z)) := by
  have t : Tendsto (fun y => ∫ z : ℂ, (damping k y z:ℂ) * (z^k*f z)) atTop
      (𝓝 (∫ z : ℂ, z^k*f z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖z^k*f z‖)
      (.of_forall fun y => ?_) ?_ hm.norm (ae_of_all _ fun z => ?_)
    · have e : Measurable (fun z => (damping k y z:ℂ)) := by unfold damping; fun_prop
      exact e.aestronglyMeasurable.mul hm.aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with y hy
      refine ae_of_all _ fun z => ?_
      obtain ⟨a,b⟩ := damping_bounds k hy z
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg a]
      exact mul_le_of_le_one_left (norm_nonneg _) b
    · simpa using ((Complex.continuous_ofReal.tendsto _).comp
        (damping_limit k z)).mul_const (z^k*f z)
  exact t.congr' ((eventually_gt_atTop 0).mono fun _ h => (axis_formula hf k h).symm)

end
end Theory.Droplet.Multipole
