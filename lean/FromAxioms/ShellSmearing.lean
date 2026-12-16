import FromAxioms.MassShellKernel

/-!
# Translated scalar wave packets

After spatial wave-packet smearing take the Fourier transform in the
oriented energy gap. The time variable is in units of 2π, with positive
translation toward the asymptotic end selected for that leg. The opposite
translation is subtracted. The smearing below is a Schwartz test even
though the bare delta sequence is not.
-/
namespace FromAxioms.ShellSmearing
open MassShellKernel FourierTransform MeasureTheory Filter Topology
noncomputable section

abbrev Test := SchwartzMap ℝ ℂ

structure Window where
  profile : Test
  compact : HasCompactSupport profile
  unit_mass : (∫ x, profile x) = 1

def shift (w : Window) (T : ℝ) : Test :=
  𝓕 (SchwartzMap.compSubConstCLM ℂ T w.profile)

theorem translate (w : Window) (T s : ℝ) :
    shift w T s = wave T s * (𝓕 w.profile) s := by
  simp only [shift,SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul,smul_eq_mul]
  rw [← integral_add_right_eq_self _ T,← integral_const_mul]
  congr 1
  funext x
  change wave (x+T) s * w.profile (x+T-T) = wave T s * (wave x s * w.profile x)
  rw [add_sub_cancel_right,← mul_assoc]
  unfold wave
  rw [← QuantumField.phase_add]
  congr 2
  ring

def amputate (w : Window) (T : ℝ) : Test := shift w T - shift w (-T)

open Complex in
theorem symbol (w : Window) (T s : ℝ) :
    amputate w T s = -2*Real.pi*I*s*kernel T s*(𝓕 w.profile) s := by
  rw [amputate, sub_apply, translate, translate,← sub_mul, endpoints]

theorem restriction (w : Window) (f : Test) :
    Tendsto (fun T => ∫ s, kernel T s * ((𝓕 w.profile) s * f s)) atTop (𝓝 (f 0)) := by
  have h : (𝓕 w.profile) 0 = 1 := by
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq]
    simpa using w.unit_mass
  have hr := delta (SchwartzMap.smulLeftCLM ℂ (𝓕 w.profile : Test) f)
  simpa only [SchwartzMap.smulLeftCLM_apply_apply (𝓕 w.profile : Test).hasTemperateGrowth,
    smul_eq_mul,h,one_mul] using hr

end
end FromAxioms.ShellSmearing
