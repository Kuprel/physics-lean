import math.ConnectionRates
import math.ConnectionLimit

/-!
# The one-form in Cartesian coordinates

With the orientation α(v) = Im(conj(W) v), the two real components
are −Im(W) and Re(W). These expressions agree with the integrals
appearing in the metric.
-/
namespace Theory.Droplet
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate

def first (f : ℂ → ℝ) (a b y : ℝ) := -integrate (swap wind) f a b y
def second (f : ℂ → ℝ) : Profile ℝ := integrate wind f

variable {f : ℂ → ℝ} (hf : Integrable f)
include hf

theorem vector_re (a b y : ℝ) (hy : 0 < y) :
    (vector f ⟨a,b⟩ y).re = second f a b y := by
  rw [vector, Complex.smul_re, ← RCLike.re_eq_complex_re, ← integral_re (vector_integrable hf _ hy),
    second, integrate]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  simp only [RCLike.re_eq_complex_re, vectorKernel, norm_sub_rev z, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.smul_re, smul_eq_mul,
    entry, wind, den, inv_pow]
  ring

theorem vector_im (a b y : ℝ) (hy : 0 < y) :
    -(vector f ⟨a,b⟩ y).im = first f a b y := by
  rw [first, neg_inj, vector, Complex.smul_im, ← RCLike.im_eq_complex_im,
    ← integral_im (vector_integrable hf _ hy), integrate]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  simp only [RCLike.im_eq_complex_im, vectorKernel, norm_sub_rev z, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.smul_im, smul_eq_mul,
    entry, swap, wind, den, inv_pow]
  ring

theorem components (x : ℂ) {y : ℝ} (hy : 0 < y) (v : ℂ) :
    (conj (vector f x y) * v).im =
      first f x.re x.im y * v.re + second f x.re x.im y * v.im := by
  rw [← vector_im hf _ _ _ hy, ← vector_re hf _ _ _ hy, Complex.eta, Complex.mul_im,
    Complex.conj_im, Complex.conj_re, add_comm]

theorem rate_second (a b y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun t => second f t b y) (integrate along f a b y) a := by
  refine parameter hf control_wind control_along id (fun _ => b) (fun _ => y) hy
    continuousAt_const ?_
  intro t _ z
  simpa only [one_smul] using! (wind_x (t-z.re) (b-z.im) hy).scomp t
    ((hasDerivAt_id' t).sub_const z.re)

theorem rate_first (a b y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun t => first f a t y) (-integrate (swap along) f a b y) b := by
  apply HasDerivAt.fun_neg
  refine parameter hf control_wind.swap control_along.swap (fun _ => a) id (fun _ => y) hy
    continuousAt_const ?_
  intro t _ z
  simpa only [one_smul] using! (wind_x (t-z.im) (a-z.re) hy).scomp t
    ((hasDerivAt_id' t).sub_const z.im)

theorem rise_second (a b y : ℝ) (hy : 0 < y) :
    HasDerivAt (second f a b) (integrate liftRate f a b y) y :=
  parameter hf control_wind control_lift (fun _ => a) (fun _ => b) id hy
    continuousAt_id (fun _ ht _ => wind_y _ _ ht)

theorem rise_first (a b y : ℝ) (hy : 0 < y) :
    HasDerivAt (first f a b) (-integrate (swap liftRate) f a b y) y :=
  (parameter hf control_wind.swap control_lift.swap (fun _ => a) (fun _ => b) id hy
    continuousAt_id (fun _ ht _ => wind_y _ _ ht)).fun_neg

end
end Theory.Droplet
