import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The half-space kernel for the Lin–Lunin–Maldacena scalar

The unnormalized kernel is y²/(|x−z|²+y²)². Its planar integral is π.
Rescaling to height one proves convergence back to every bounded
continuous boundary datum. See equations (2.12)–(2.14) of
Lin, Lunin and Maldacena, arXiv:hep-th/0409174.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology

def kernel (x : ℂ) (y : ℝ) (z : ℂ) := y^2 / (‖z-x‖^2 + y^2)^2

theorem kernel_nonneg (x : ℂ) (y : ℝ) (z : ℂ) : 0 ≤ kernel x y z := by
  unfold kernel
  positivity

theorem kernel_pos (x : ℂ) {y : ℝ} (hy : 0 < y) (z : ℂ) : 0 < kernel x y z := by
  unfold kernel
  positivity

theorem kernel_cont (x : ℂ) {y : ℝ} (hy : 0 < y) : Continuous (kernel x y) := by
  unfold kernel
  fun_prop (disch := intros; positivity)

theorem kernel_bound (x : ℂ) {y : ℝ} (hy : 0 < y) (z : ℂ) : kernel x y z ≤ 1/y^2 := by
  rw [kernel, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← sq]
  gcongr
  exact le_add_of_nonneg_left (sq_nonneg _)

def weight (w : ℂ) := 1 / (‖w‖^2+1)^2

theorem weight_pos (w : ℂ) : 0 < weight w := by unfold weight; positivity

theorem radial_mass :
    (∫ r in Ioi (0:ℝ), r * (1 / (r^2+1)^2)) = 1/2 := by
  let g (r : ℝ) := (-1/2) / (r^2+1)
  have hd (r : ℝ) (_ : r ∈ Ici (0:ℝ)) :
      HasDerivAt g (r * (1 / (r^2+1)^2)) r := by
    apply ((hasDerivAt_const r (-1/2 : ℝ)).div
      (((hasDerivAt_id' r).pow 2).add_const 1) (by dsimp; positivity)).congr_deriv
    simp only [Pi.pow_apply]
    ring
  have ht : Tendsto g atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 (tendsto_pow_atTop (by decide : 2 ≠ 0)))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun r h =>
    mul_nonneg (le_of_lt h) (by positivity)) ht]
  norm_num [g]

theorem weight_mass : (∫ w, weight w) = Real.pi := by
  unfold weight
  rw [integral_fun_norm_addHaar (volume : Measure ℂ) (fun r => 1 / (r^2+1)^2)]
  simp only [Complex.finrank_real_complex, Measure.real, Complex.volume_ball,
    ENNReal.ofReal_one, one_pow, one_mul, ENNReal.coe_toReal, NNReal.coe_real_pi,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, show 2-1 = 1 by rfl, pow_one, radial_mass]
  ring

theorem weight_integrable : Integrable weight := by
  by_contra h
  exact Real.pi_ne_zero (weight_mass.symm.trans (integral_undef h))

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def extend (f : ℂ → H) (x : ℂ) (y : ℝ) := Real.pi⁻¹ • ∫ z, kernel x y z • f z

theorem rescale (f : ℂ → H) (x : ℂ) {y : ℝ} (hy : 0 < y) :
    extend f x y = Real.pi⁻¹ • ∫ w, weight w • f (y • w + x) := by
  have e (w : ℂ) : y^2 * kernel x y (y • w + x) = weight w := by
    rw [kernel, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos hy, weight]
    field_simp
  apply congrArg (Real.pi⁻¹ • ·)
  simp_rw [← e, mul_smul]
  rw [integral_smul]
  have a := Measure.integral_comp_smul_of_nonneg (volume : Measure ℂ)
    (fun z => kernel x y (z+x) • f (z+x)) y (hR := hy.le)
  rw [a, Complex.finrank_real_complex, smul_inv_smul₀ (pow_ne_zero _ hy.ne')]
  exact (integral_add_right_eq_self (fun z => kernel x y z • f z) x).symm

variable [CompleteSpace H]

theorem boundary {f : ℂ → H} (hc : Continuous f) {C : ℝ} (hb : ∀ z, ‖f z‖ ≤ C) (x : ℂ) :
    Tendsto (extend f x) (𝓝[>] (0:ℝ)) (𝓝 (f x)) := by
  have h : Tendsto (fun y : ℝ => ∫ w, weight w • f (y • w + x)) (𝓝[>] 0)
      (𝓝 (∫ w, weight w • f x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun w => weight w * C)
      (Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y =>
        Eventually.of_forall fun w => ?_) (weight_integrable.mul_const C)
      (Eventually.of_forall fun w => ?_)
    · exact (show Continuous (fun w => weight w • f (y • w + x)) by
        unfold weight; fun_prop (disch := intros; positivity)).aestronglyMeasurable
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (weight_pos _)]
      exact mul_le_mul_of_nonneg_left (hb _) (weight_pos _).le
    · simpa using (show Continuous (fun y : ℝ => weight w • f (y • w + x)) by
        fun_prop).continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  rw [integral_smul_const, weight_mass] at h
  have m := h.const_smul Real.pi⁻¹
  rw [inv_smul_smul₀ Real.pi_ne_zero] at m
  exact m.congr' (mem_of_superset self_mem_nhdsWithin fun _ hy => (rescale f x hy).symm)

end
end Theory.Droplet
