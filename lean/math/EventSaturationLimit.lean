import math.EventCubicCorrection

/-!
# Convergence to an invisible radial null boundary

The perturbation tends uniformly to zero. Off the target its
first derivative tends to zero as well. At the target it has
the derivative required to saturate the null inequality.
-/
namespace Theory.EventGeometry.Spherical.Radial.Perturb
noncomputable section
open Real Set Filter Topology

namespace Saturation

theorem balance (n : ℕ) (t : ℝ) :
    (n:ℝ)*t^2*fade n t^2 = fade n t - fade n t^2 := by
  unfold fade
  field_simp
  ring

theorem expansion (n : ℕ) (r : ℝ) :
    ((profile n).val r).2 =
      let t := r-20
      (b t*peak t+t*(b₁*peak t+b t*slope t))*fade n t -
        (2*b t*peak t)*(fade n t-fade n t^2) := by
  simp only [profile,shifted,value,main,grad,← balance]
  ring

theorem off_center (r : ℝ) (h : r ≠ 20) :
    Tendsto (fun n => (profile n).val r) atTop (𝓝 0) := by
  let t := r-20
  have u : Tendsto (fun n => fade n t) atTop (𝓝 0) :=
    fade_limit (sub_ne_zero.mpr h)
  change Tendsto (fun n => (((profile n).val r).1, ((profile n).val r).2)) atTop (𝓝 ((0:ℝ),0))
  apply Tendsto.prodMk_nhds
  · simpa only [mul_zero] using! (u.const_mul (b t*peak t)).const_mul t
  have v := (u.const_mul (b t*peak t+t*(b₁*peak t+b t*slope t))).sub
    ((u.sub (u.pow 2)).const_mul (2*b t*peak t))
  norm_num at v
  apply v.congr'
  exact Eventually.of_forall fun n => (expansion n r).symm

theorem estimate {r : ℝ} (p : |r-20| ≤ 1) (n : ℕ) :
    |((profile n).val r).1| ≤ |(r-20)*fade n (r-20)| := by
  let t := r-20
  rw [profile,shifted,value]
  change |t*main n t| ≤ _
  rw [main,← mul_assoc,mul_right_comm,abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [abs_mul,abs_of_nonneg (height t).1]
  exact mul_le_one₀ (rangeB p).2 (height _).1 (height _).2

theorem local_abs {r : ℝ} (h : r ∈ window 20) : |r-20| ≤ 1 := by
  obtain ⟨m,l⟩ := h
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem bounded (n : ℕ) (r : ℝ) : |((profile n).val r).1| ≤ 1 := by
  by_cases w : r ∈ window 20
  · have t := local_abs w
    apply (estimate t n).trans
    rw [abs_mul,abs_of_pos (rangeFade _ _).1]
    exact mul_le_one₀ t (rangeFade _ _).1.le (rangeFade _ _).2
  simp [(profile n).property.2.2 r w]

theorem shrinks_uniformly {δ : ℝ} (d : 0 < δ) :
    ∀ᶠ n in atTop, ∀ r, |((profile n).val r).1| < δ := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (1/δ^2))] with n g r
  by_cases w : r ∈ window 20
  · apply (estimate (local_abs w) n).trans_lt
    have e := (div_lt_iff₀ (sq_pos_of_pos d)).mp g
    have p : 0 < (n:ℝ) := (by positivity : 0 < 1/δ^2).trans g
    exact (sq_lt_sq₀ (abs_nonneg _) d.le).mp
      ((mul_lt_mul_iff_right₀ p).mp ((small_fade n (r-20)).trans_lt e))
  simp [(profile n).property.2.2 r w,d]

end Saturation

end
end Theory.EventGeometry.Spherical.Radial.Perturb
