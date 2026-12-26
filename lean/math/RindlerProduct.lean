import Mathlib
import math.Irreducible

/-!
# Continuum Klein–Gordon normalization in logarithmic coordinates

Write τ for future boost time, and x for the oriented spatial logarithm
divided by 2π. The slice measure times the unit normal derivative is
2π dx ∂τ. Use angular boost frequency s. Generalized modes are paired
with Schwartz packets, so no inner product of two plane waves is taken.
-/
namespace Theory.RindlerProduct
noncomputable section
open MeasureTheory Complex Filter Set Topology
open scoped SchwartzMap FourierTransform ComplexConjugate

abbrev Test := 𝓢(ℝ, ℂ)
abbrev Wave := ℝ → ℝ → ℂ
def plane (s : ℝ) : Wave := fun τ x =>
  Complex.exp (I * s * ((2 * Real.pi * x - τ : ℝ) : ℂ))

def scale (s : ℝ) := Real.sqrt (4 * Real.pi * |s|)
def mode (s : ℝ) : Wave := fun τ x => (scale s : ℂ)⁻¹ * plane s τ x
def packet (f : Test) : Wave := fun τ x => f (x - τ / (2 * Real.pi))
def velocity (g : Wave) (x : ℝ) := deriv (fun τ => g τ x) 0

theorem scale_pos {s : ℝ} (hs : s ≠ 0) : 0 < scale s := by
  unfold scale
  positivity

theorem scale_sq (s : ℝ) : scale s ^ 2 = 4 * Real.pi * |s| :=
  Real.sq_sqrt (by positivity)

theorem plane_deriv (s τ x : ℝ) :
    HasDerivAt (fun t => plane s t x) (-(I * s) * plane s τ x) τ := by
  have h := ((((hasDerivAt_const τ (2 * Real.pi * x)).sub (hasDerivAt_id' τ)).ofReal_comp).const_mul
    (I * (s:ℂ))).cexp
  convert! h using 1
  simp [plane,mul_comm]

theorem mode_deriv (s τ x : ℝ) :
    HasDerivAt (fun t => mode s t x) (-(I * s) * mode s τ x) τ := by
  convert! (plane_deriv s τ x).const_mul (scale s : ℂ)⁻¹ using 1
  unfold mode
  ring

theorem negative (s τ x : ℝ) : mode (-s) τ x = conj (mode s τ x) := by
  simp [mode,scale,plane,← Complex.exp_conj,map_ofNat]

theorem packet_deriv (f : Test) (τ x : ℝ) :
    HasDerivAt (fun t => packet f t x)
      (-(2*(Real.pi:ℂ))⁻¹ * deriv f (x - τ / (2 * Real.pi))) τ := by
  have h := (hasDerivAt_const τ x).sub ((hasDerivAt_id' τ).div_const (2*Real.pi))
  have hd := (f.differentiable _).hasDerivAt.scomp τ h
  convert! hd using 1
  simp [Complex.real_smul]

theorem velocity_packet (f : Test) (x : ℝ) :
    velocity (packet f) x = -(2*(Real.pi:ℂ))⁻¹ * deriv f x := by
  simpa [velocity] using (packet_deriv f 0 x).deriv

def current (g h : Wave) (x : ℝ) : ℂ :=
  2 * Real.pi * I * (conj (g 0 x) * velocity h x - conj (velocity g x) * h 0 x)

def kg (g h : Wave) := ∫ x, current g h x

theorem kernel (s x : ℝ) :
    conj (plane s 0 x) = Complex.exp (((-2 * Real.pi * x * s : ℝ):ℂ) * I) := by
  rw [plane,← Complex.exp_conj]
  congr 1
  simp [map_ofNat]
  ring

theorem kernel_finite (s : ℝ) {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable (fun x => conj (plane s 0 x) * f x) := by
  have hc : Continuous (fun x => conj (plane s 0 x)) := by unfold plane; fun_prop
  apply hf.norm.mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  exact ae_of_all _ fun x => by
    simp only [Pi.mul_apply,kernel,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,le_refl]

theorem transform (s : ℝ) (f : ℝ → ℂ) :
    ∫ x, conj (plane s 0 x) * f x = 𝓕 f s := by
  simp only [kernel,Real.fourier_real_eq_integral_exp_smul,smul_eq_mul]

theorem flux (s : ℝ) (f : Test) (x : ℝ) :
    current (mode s) (packet f) x =
      (scale s : ℂ)⁻¹ * (-I * (conj (plane s 0 x) * deriv f x) +
        (2 * Real.pi * s) * (conj (plane s 0 x) * f x)) := by
  have hd : velocity (mode s) x = -(I * s) * mode s 0 x := (mode_deriv s 0 x).deriv
  rw [current,hd,velocity_packet]
  simp only [mode,packet,zero_div,sub_zero,map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal,map_inv₀]
  field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]
  ring_nf
  simp [I_sq]

theorem integrable_deriv (f : Test) : Integrable (deriv f) := by
  have he : deriv f = ⇑(SchwartzMap.derivCLM ℂ ℂ f) :=
    funext fun _ => (SchwartzMap.derivCLM_apply ℂ f _).symm
  rw [he]
  exact SchwartzMap.integrable _

theorem finite (s : ℝ) (f : Test) : Integrable (current (mode s) (packet f)) := by
  simp_rw [funext (flux s f)]
  exact (((kernel_finite s (integrable_deriv f)).const_mul _).add
    ((kernel_finite s f.integrable).const_mul _)).const_mul _

/-- A signed frequency contributes four times π times its frequency
before division by the normalization of the first mode. -/
theorem product (s : ℝ) (f : Test) :
    kg (mode s) (packet f) = (scale s : ℂ)⁻¹ * (4 * Real.pi * s) * 𝓕 (⇑f) s := by
  rw [kg,funext (flux s f),integral_const_mul,
    integral_add ((kernel_finite s (integrable_deriv f)).const_mul _)
      ((kernel_finite s f.integrable).const_mul _),
    integral_const_mul,integral_const_mul,transform,transform,
    Real.fourier_deriv f.integrable f.differentiable (integrable_deriv f)]
  simp only [smul_eq_mul]
  linear_combination (-2 * Real.pi * s * (scale s : ℂ)⁻¹ * 𝓕 (⇑f) s) * I_sq


def coefficient (f : Test) (s : ℝ) : ℂ := scale s * 𝓕 (⇑f) s

theorem normalized {s : ℝ} (hs : 0 < s) (f : Test) :
    kg (mode s) (packet f) = coefficient f s ∧
    kg (mode (-s)) (packet f) = -coefficient f (-s) := by
  have h : (scale s : ℂ) ^ 2 = (4 * (Real.pi:ℂ) * s) := by
    exact_mod_cast (scale_sq s).trans (by rw [abs_of_pos hs])
  have hn := ofReal_ne_zero.mpr (scale_pos hs.ne').ne'
  have e : scale (-s) = scale s := by simp [scale]
  rw [product,product,coefficient,coefficient,e,ofReal_neg,mul_neg,← h]
  constructor <;> field_simp

/-- Fourier inversion gives the synthesis corresponding to these KG
coefficients. The value at zero frequency has measure zero. -/
theorem resolution (f : Test) (τ x : ℝ) :
    packet f τ x =
      (∫ s in Ioi (0:ℝ), mode s τ x * kg (mode s) (packet f)) -
      (∫ s in Ioi (0:ℝ), conj (mode s τ x) * kg (mode (-s)) (packet f)) := by
  let g := fun s => plane s τ x * 𝓕 (⇑f) s
  have hg : Integrable g := by
    have hi : Integrable (𝓕 (⇑f)) := by
      rw [← SchwartzMap.fourier_coe]
      exact SchwartzMap.integrable _
    have he : Continuous (fun s => plane s τ x) := by unfold plane; fun_prop
    apply hi.norm.mono' (he.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    refine ae_of_all _ fun s => ?_
    simp [plane,Complex.norm_exp]
  have hi : packet f τ x = ∫ s, g s := by
    let y := x - τ / (2 * Real.pi)
    have e := congrFun (congrArg (fun φ : Test => ⇑φ) (FourierTransform.fourierInv_fourier_eq (F := Test) f)) y
    simp only [SchwartzMap.fourierInv_coe,SchwartzMap.fourier_coe,
      Real.fourierInv_eq_fourier_neg] at e
    rw [Real.fourier_real_eq_integral_exp_smul] at e
    refine e.symm.trans (integral_congr_ae (ae_of_all _ fun s => ?_))
    simp only [g,plane,smul_eq_mul]
    congr 2
    unfold y
    push_cast
    field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]
  have he (s : ℝ) (hs : s ≠ 0) : mode s τ x * coefficient f s = g s := by
    simp only [g,mode,coefficient]
    field_simp [ofReal_ne_zero.mpr (scale_pos hs).ne']
  rw [hi,← integral_add_compl (s := Ioi 0) measurableSet_Ioi hg,compl_Ioi,
    ← show (∫ s in Ioi (0:ℝ), g (-s)) = ∫ s in Iic 0, g s by
      rw [integral_comp_neg_Ioi,neg_zero],sub_eq_add_neg,← integral_neg]
  congr 1
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    dsimp
    rw [(normalized hs f).1,he s (show 0 < s from hs).ne']
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    dsimp
    rw [← negative,(normalized hs f).2,mul_neg,neg_neg,he _ (neg_ne_zero.mpr (show 0 < s from hs).ne')]

end
end Theory.RindlerProduct
