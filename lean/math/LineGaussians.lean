import math.LineVariance
import math.WeakLineODE

/-!
# Sharp uncertainty on the real line

The equality states have an arbitrary complex quadratic exponent with
strictly negative real quadratic part. The imaginary part allows both
a linear and a quadratic phase.
-/
namespace Theory.Line
open MeasureTheory Complex CanonicalDomains
open scoped InnerProductSpace ContDiff
noncomputable section

def polynomial (A B : ℂ) (x : ℝ) : ℂ := (A/2) * (x : ℂ)^2 + B * x

def packet (A B C : ℂ) (x : ℝ) : ℂ := C * exp (polynomial A B x)

/-- A translated Gaussian with arbitrary normalization and polynomial phase. -/
def Gaussian (f : H) := ∃ A B C : ℂ, A.re < 0 ∧ C ≠ 0 ∧ ⇑f =ᵐ[volume] packet A B C

theorem polynomial_smooth (A B : ℂ) : ContDiff ℝ ∞ (polynomial A B) := by
  have he : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := ofRealCLM.contDiff
  exact (contDiff_const.mul (he.pow 2)).add (contDiff_const.mul he)

theorem polynomial_deriv (A B : ℂ) (x : ℝ) :
    HasDerivAt (polynomial A B) (A * x + B) x := by
  have e := (hasDerivAt_id' x).ofReal_comp
  have h := ((e.pow 2).const_mul (A/2)).add (e.const_mul B)
  convert h using 1 <;> first | rfl | (simp; ring)

theorem packet_smooth (A B C : ℂ) : ContDiff ℝ ∞ (packet A B C) :=
  contDiff_const.mul (polynomial_smooth A B).cexp

theorem packet_deriv (A B C : ℂ) (x : ℝ) :
    deriv (packet A B C) x = (A * x + B) * packet A B C x := by
  rw [show deriv (packet A B C) x = _ from
    (((polynomial_deriv A B x).cexp).const_mul C).deriv]
  unfold packet
  ring

theorem solve_affine {f d : ℝ → ℂ} (h : WeakSlope f d) (hf : LocallyIntegrable f volume)
    (hd : LocallyIntegrable d volume) {A B : ℂ}
    (he : ∀ᵐ x, d x = (A * x + B) * f x) :
    ∃ C : ℂ, f =ᵐ[volume] packet A B C := by
  let w (x : ℝ) := exp (-polynomial A B x)
  have hs : ContDiff ℝ ∞ w := (polynomial_smooth A B).neg.cexp
  have e : ∀ᵐ x, deriv w x * f x + w x * d x = 0 := by
    filter_upwards [he] with x hx
    have u : deriv w x = w x * (-(A * x + B)) := (polynomial_deriv A B x).neg.cexp.deriv
    rw [u,hx]
    ring
  obtain ⟨C,hc⟩ := h.factor hf hd hs e
  refine ⟨C,?_⟩
  filter_upwards [hc] with x hx
  rw [packet,← hx]
  unfold w
  rw [mul_right_comm,← exp_add,neg_add_cancel,exp_zero,one_mul]

variable {s : ℝ} {f q p : H}

def multiplier (s : ℝ) : ℂ := (-I * (s:ℂ))⁻¹

theorem multiplier_re (s : ℝ) (c : ℂ) : (multiplier s * c).re = -c.im / s := by
  have e : multiplier s * c = I * c / s := by
    unfold multiplier
    rw [mul_inv_rev,inv_neg,show I⁻¹ = -I from inv_eq_of_mul_eq_one_right (by rw [mul_neg,I_mul_I,neg_neg]),neg_neg,div_eq_mul_inv]
    ring
  rw [e,div_ofReal_re]
  simp

theorem local_slope (s : ℝ) (p : H) :
    LocallyIntegrable (fun x => multiplier s * p x) volume :=
  (local_lp p).continuous_mul continuous_const

namespace FiniteMoments
variable (h : FiniteMoments s f q p)
include h

theorem gaussian_of_eq (hs : 0 < s) (he : determinant f q p = s^2/4) : Gaussian f := by
  obtain ⟨c,hc⟩ := (h.equality_iff hs.ne').mp he
  let d := (mean f p : ℂ) - c * mean f q
  have e : p = c • q + d • f := affine hc
  have w : ∀ᵐ x, multiplier s * p x =
      (multiplier s * c * (x : ℂ) + multiplier s * d) * f x := by
    filter_upwards [position_ae h.pos,Lp.coeFn_add (c • q) (d • f),
      Lp.coeFn_smul c q,Lp.coeFn_smul d f] with x hx ha hb hd
    rw [e,ha,Pi.add_apply,hb,hd,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,hx]
    ring
  obtain ⟨C,hC⟩ := solve_affine (slope_of_graph hs.ne' h.mom) (local_lp f) (local_slope s p) w
  have hpos : 0 < c.im :=
    pos_of_mul_pos_left (show 0 < c.im * variance f q from
      (h.slope_im hc).symm ▸ half_pos hs) (sq_nonneg _)
  refine ⟨_,_,C,?_,?_,hC⟩
  · rw [multiplier_re]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hpos) hs
  · intro hz
    have z : f = 0 := by
      apply Lp.ext
      filter_upwards [hC,Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx hx'
      rw [hx,hx',packet,hz,zero_mul,Pi.zero_apply]
    have hn := h.norm
    simp [z] at hn

theorem eq_of_gaussian (hs : s ≠ 0) (hg : Gaussian f) : determinant f q p = s^2/4 := by
  obtain ⟨A,B,C,_,_,e⟩ := hg
  have u := (slope_of_graph hs h.mom).identify (local_slope s p) (packet_smooth A B C) e
  let k := -I * (s:ℂ)
  have hk : k ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (ofReal_ne_zero.mpr hs)
  apply h.equality_of_affine hs (c := k*A) (d := k*B)
  apply Lp.ext
  filter_upwards [position_ae h.pos,e,u,Lp.coeFn_add ((k*A) • q) ((k*B) • f),
    Lp.coeFn_smul (k*A) q,Lp.coeFn_smul (k*B) f] with x hx hf hu ha hb hd
  change k⁻¹ * p x = _ at hu
  rw [packet_deriv,← hf] at hu
  rw [ha,Pi.add_apply,hb,hd,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,hx,
    ← mul_inv_cancel_left₀ hk (p x),hu]
  ring

/-- The sharp determinant inequality and its complete equality criterion. -/
theorem uncertainty (hs : 0 < s) :
    s^2/4 ≤ variance f q * variance f p - covariance f q p ^ 2 ∧
    (variance f q * variance f p - covariance f q p ^ 2 = s^2/4 ↔ Gaussian f) :=
  ⟨h.determinant_bound,h.gaussian_of_eq hs,h.eq_of_gaussian hs.ne'⟩

/-- Equality for the spread product requires the covariance to vanish. -/
theorem spread_uncertainty (hs : 0 < s) :
    s/2 ≤ spread f q * spread f p ∧
    (spread f q * spread f p = s/2 ↔ Gaussian f ∧ covariance f q p = 0) := by
  refine ⟨by simpa [abs_of_pos hs] using h.product_bound,?_⟩
  rw [h.product_eq hs.le,determinant,(h.uncertainty hs).2]

end FiniteMoments
end
end Theory.Line
