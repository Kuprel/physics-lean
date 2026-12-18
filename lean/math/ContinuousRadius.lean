import math.ContinuousTranslations
import math.SchrodingerPotential

/-!
# The two bounded generators have squared radius r² on every vector
-/
namespace Theory.ContinuousGenerators
open MeasureTheory Filter SpinLittle ContinuousSpin PauliLubanski Matrix
open scoped ContinuousSpin ComplexConjugate Topology InnerProductSpace
noncomputable section
open CircleWeight LightModes
open Complex (I)

open SchrodingerMath

theorem bounded (r a b : ℝ) : Potential.Bounded σ (frequency r a b) := by
  let f : C(Circle,ℝ) := ⟨_,freq_cont r a b⟩
  refine ⟨(freq_cont r a b).measurable,‖f‖,ae_of_all σ fun z => ?_⟩
  exact (Real.norm_eq_abs _).symm.le.trans (f.norm_coe_le_norm z)

def translation (r a b : ℝ) : Fiber →L[ℂ] Fiber := Potential.mult (bounded r a b)

theorem translates (r a b : ℝ) (f : Fiber) :
    ⇑(translation r a b f) =ᵐ[σ] fun z => (frequency r a b z : ℂ) * f z :=
  Potential.mult_ae _ _

theorem strong_translation (r : ℝ) (s : Bool) (a b : ℝ) (f : Fiber) :
    HasDerivAt (fun t => D r s (move (a*t) (b*t) 0) f) (-I • translation r a b f) 0 :=
  (translation_rate _ _ _ _ _ _).mpr (translates _ _ _ _)

theorem orbit_radius (r : ℝ) (f : Fiber) :
    translation r 1 0 (translation r 1 0 f) + translation r 0 1 (translation r 0 1 f) =
      (r^2) • f := by
  apply Lp.ext
  refine EventuallyEq.trans (Lp.coeFn_add _ _) ?_
  filter_upwards [translates r 1 0 (translation r 1 0 f),translates r 0 1 (translation r 0 1 f),
    translates r 1 0 f,translates r 0 1 f,Lp.coeFn_smul (r^2) f]
    with z hx hy a b e
  simp only [Pi.add_apply,hx,hy,a,b,e,Pi.smul_apply,Complex.real_smul]
  have h := congrArg Complex.ofReal (radius r z)
  push_cast at h
  push_cast
  linear_combination f z * h

def up (r a b : ℝ) : ℂ := (r:ℂ)*(a - b*I)/2
def downCoeff (r a b : ℝ) : ℂ := (r:ℂ)*(a + b*I)/2

theorem bands (r a b : ℝ) (k : ℤ) (z : Circle) :
    (frequency r a b z : ℂ) * mode k z =
      up r a b * mode (k+1) z + downCoeff r a b * mode (k-1) z := by
  have e (m : ℤ) : mode (k+m) z = mode k z * mode m z := by
    simp only [mode_apply,zpow_add₀ (Circle.coe_ne_zero z)]
  have h : mode (-1) z = conj (z:ℂ) := by simp [mode_apply,← Circle.coe_inv_eq_conj]
  rw [sub_eq_add_neg,e,e,h,mode_apply 1,frequency,up,downCoeff]
  push_cast
  rw [Complex.re_eq_add_conj,Complex.im_eq_sub_conj]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

theorem translate_wave (r a b : ℝ) (k : ℤ) :
    translation r a b (LightModes.wave k) =
      up r a b • LightModes.wave (k+1) + downCoeff r a b • LightModes.wave (k-1) := by
  apply Lp.ext
  refine (translates _ _ _ _).trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
  filter_upwards [Lp.coeFn_smul (up r a b) (LightModes.wave (k+1)),
    Lp.coeFn_smul (downCoeff r a b) (LightModes.wave (k-1)),
    sample k,sample (k+1),sample (k-1)] with z p q d e g
  simp only [Pi.add_apply,p,q,Pi.smul_apply,smul_eq_mul,d,e,g,bands]


end
end Theory.ContinuousGenerators
