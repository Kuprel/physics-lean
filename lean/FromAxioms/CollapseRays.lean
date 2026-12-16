import FromAxioms.RindlerMixing

/-!
# Scaling of an outgoing packet on a collapsing null shell

Let R be the Schwarzschild radius. On the shell the flat outgoing
affine coordinate relative to the last escaping ray is −2(r−R).
Translate the detector by T and dilate this affine coordinate by
exp(T/(2R))/(2R). The right half of the rescaled null line is then
U = −exp(2πx). The exact tortoise coordinate leaves a nonlinear correction
to the translated retarded time. Control this correction before taking
the Fourier transform, including the tails of the packet.
-/
namespace FromAxioms.CollapseRays
open Real Filter Topology MeasureTheory RindlerProduct FourierTransform
noncomputable section

def shrink (R T : ℝ) := exp (-T/(2*R))
def radius (R T x : ℝ) := R * (1 + shrink R T * exp (2*π*x))
def tortoise (R r : ℝ) := r + R * log ((r-R)/R)
def retarded (R r : ℝ) := 2*R - 2*tortoise R r
def shift (R T x : ℝ) := x + shrink R T * exp (2*π*x) / (2*π)

variable {R : ℝ}

theorem affine (hR : 0 < R) (T x : ℝ) :
    R < radius R T x ∧
    -2*(radius R T x - R)/(2*R*shrink R T) = -exp (2*π*x) := by
  have hq : 0 < shrink R T := exp_pos _
  unfold radius
  constructor
  · nlinarith [show 0 < R * (shrink R T * exp (2*π*x)) by positivity]
  · field_simp
    ring

theorem matching (hR : 0 < R) (T x : ℝ) :
    retarded R (radius R T x) - T = -4*π*R*shift R T x := by
  have e : (radius R T x - R)/R = shrink R T * exp (2*π*x) := by
    unfold radius
    field_simp
    ring
  rw [retarded,tortoise,e,radius,shift,shrink,← exp_add,log_exp]
  field_simp
  ring

theorem shrinking (hR : 0 < R) : Tendsto (shrink R) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const (by positivity : 0 < 2*R))

theorem shift_limit (hR : 0 < R) (x : ℝ) :
    Tendsto (fun T => shift R T x) atTop (𝓝 x) := by
  simpa [shift] using!
    (((shrinking hR).mul_const (exp (2*π*x))).div_const (2*π)).const_add x

private theorem control {T : ℝ} (hR : 0 < R) (ht : 0 ≤ T) (x : ℝ) :
    1+x^2 ≤ 3*(1+shift R T x ^ 2) := by
  have hq : 0 < shrink R T := exp_pos _
  have hd : 0 < shrink R T * exp (2*π*x)/(2*π) := by positivity
  unfold shift
  by_cases hx : 0 ≤ x
  · nlinarith [sq_nonneg (x + shrink R T * exp (2*π*x)/(2*π))]
  · have h1 : shrink R T ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr ht) (by positivity))
    have h2 : exp (2*π*x) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
      (by positivity) (le_of_not_ge hx))
    have h3 : shrink R T * exp (2*π*x)/(2*π) ≤ 1 := by
      rw [div_le_iff₀ (by positivity : 0 < 2*π)]
      linarith [mul_le_of_le_one_right hq.le h2,Real.pi_gt_three]
    nlinarith [sq_nonneg (x + 2*(shrink R T * exp (2*π*x)/(2*π)))]


/-- Classical radiation data for one partial wave after separating the
positive-frequency reflected channel. The first argument of the field is
the regular advanced coordinate exp(v/(2R)), the second is −u/(4πR).
The boundary is the transmitted profile. The uniform decay estimate on
the escaping part and regularity of the trace are scattering inputs. -/
structure Trace (R : ℝ) where
  field : ℝ × ℝ → ℂ
  limit : Test
  shell : ℝ → Test
  regular : ∀ x, ContinuousAt field (0,x)
  past : ∀ x, field (0,x) = limit x
  pull : ∀ T x, shell T x = field (shrink R T, (retarded R (radius R T x) - T)/(-4*π*R))
  decay : ∃ C : ℝ, ∀ q ∈ Set.Ioc (0:ℝ) 1, ∀ z, (1+z^2)*‖field (q,z)‖ ≤ C

namespace Trace
variable (F : Trace R)

theorem evaluate (hR : 0 < R) (T x : ℝ) :
    F.shell T x = F.field (shrink R T,shift R T x) := by
  rw [F.pull,matching hR,mul_div_cancel_left₀ _ (mul_ne_zero (mul_ne_zero (by norm_num) pi_pos.ne') hR.ne')]

theorem pointwise (hR : 0 < R) (x : ℝ) :
    Tendsto (fun T => F.shell T x) atTop (𝓝 (F.limit x)) := by
  simp_rw [F.evaluate hR,← F.past]
  exact (F.regular x).tendsto.comp ((shrinking hR).prodMk_nhds (shift_limit hR x))

theorem bound (hR : 0 < R) :
    ∃ C : ℝ, ∀ T : ℝ, 0 ≤ T → ∀ x, ‖F.shell T x‖ ≤ C * (1+x^2)⁻¹ := by
  obtain ⟨C,hC⟩ := F.decay
  refine ⟨3*C,fun T ht x => ?_⟩
  have hq : shrink R T ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨exp_pos _,exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr ht) (by positivity))⟩
  rw [F.evaluate hR,← div_eq_mul_inv,le_div_iff₀ (by positivity : 0 < 1+x^2)]
  have e := mul_le_mul_of_nonneg_right (control hR ht x)
    (norm_nonneg (F.field (shrink R T,shift R T x)))
  linarith [hC _ hq (shift R T x)]

theorem spectrum (hR : 0 < R) (s : ℝ) :
    Tendsto (fun T => coefficient (F.shell T) s) atTop (𝓝 (coefficient F.limit s)) := by
  obtain ⟨C,hC⟩ := F.bound hR
  simp only [coefficient,Real.fourier_real_eq_integral_exp_smul,smul_eq_mul]
  apply Tendsto.const_mul
  apply tendsto_integral_filter_of_dominated_convergence (fun x => C * (1+x^2)⁻¹) _
    _ (integrable_inv_one_add_sq.const_mul C) _
  · exact Eventually.of_forall fun T => Continuous.aestronglyMeasurable (by fun_prop)
  · filter_upwards [eventually_ge_atTop 0] with T ht
    exact Eventually.of_forall fun x => by
      simpa only [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul] using hC T ht x
  · exact Eventually.of_forall fun x => (F.pointwise hR x).const_mul _

end Trace


end
end FromAxioms.CollapseRays
