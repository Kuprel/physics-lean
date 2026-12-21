import math.AbelInversion
import math.MassEnergyEdge

/-!
# The lower mass edge at arbitrary positive times

After removing the threshold exponential and its power of time,
the scalar signal is nonincreasing for times at least one.
The residue at integer samples then gives the full limit.
-/
namespace Theory.MassUV
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real MassProfile

def scaledAt (F : ℝ → ℝ) (m t : ℝ) := exp (m*t) * (t*√t) * F t

variable {F : ℝ → ℝ} {μ : Measure ℝ} {x m t s : ℝ}

theorem scaled_kernel (a : 0 ≤ x) (p : 0 < t) :
    exp (m*t) * (t*√t) * kernel t x = exp ((m-x)*t) * profile x t⁻¹ := by
  rw [kernel_eq a p,show (m-x)*t = m*t + -t*x by ring,exp_add]
  field_simp

theorem scaled_kernel_anti (a : 0 ≤ x) (b : m ≤ x) (p : 1 ≤ s) (q : s ≤ t) :
    exp (m*t) * (t*√t) * kernel t x ≤ exp (m*s) * (s*√s) * kernel s x := by
  have u := zero_lt_one.trans_le p
  rw [scaled_kernel a (u.trans_le q),scaled_kernel a u]
  exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonpos_left q (sub_nonpos.mpr b)))
    (MassProfile.monotone x (by simpa only [one_div] using one_div_le_one_div_of_le u q)
      (inv_le_one_of_one_le₀ p)) (MassProfile.nonneg _ _) (exp_pos _).le

theorem Law.antitone (a : Law F μ) (b : μ (Iio m) = 0) :
    AntitoneOn (scaledAt F m) (Ici 1) := by
  intro s p t q u
  have v := zero_lt_one.trans_le (mem_Ici.mp p)
  have w := zero_lt_one.trans_le (mem_Ici.mp q)
  rw [scaledAt,scaledAt,a.value _ w,a.value _ v,← integral_const_mul,← integral_const_mul]
  refine integral_mono_ae ((a.integrable _ w).const_mul _) ((a.integrable _ v).const_mul _) ?_
  filter_upwards [MassLaplace.supported.mp a.support,MassLaplace.supported.mp b] with x c d
  exact scaled_kernel_anti c d p u

theorem late_sample : Tendsto (fun n : ℕ => (n+1:ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

theorem Law.residue (a : Law F μ) (b : μ (Iio m) = 0) :
    Tendsto (scaledAt F m) atTop (𝓝 (μ.real {m} * profile m 0)) := by
  have z : Antitone (fun r => scaledAt F m (max 1 r)) :=
    fun _ _ h => a.antitone b (mem_Ici.mpr (le_max_left _ _))
      (mem_Ici.mpr (le_max_left _ _)) (max_le_max_left _ h)
  have h := (tendsto_iff_tendsto_subseq_of_antitone (l:=μ.real {m} * profile m 0) z late_sample).mpr
  refine Tendsto.congr' ?_ (h ?_)
  · filter_upwards [eventually_ge_atTop 1] with r hr using by rw [max_eq_right hr]
  have v := RadialTrace.samples a
  apply (MassProfile.residue v.finite b).congr
  intro n
  rw [Function.comp_apply,max_eq_right (le_add_of_nonneg_left (Nat.cast_nonneg n)),v.scaled_eq]
  rfl

end
end Theory.MassUV
