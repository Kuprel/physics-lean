import math.WeakConstant
import math.LineCommutator

/-!
# Weak first-order equations on the line

Test a weak derivative against smooth compactly supported functions.
Multiplication by a smooth integrating factor is local and does not
require that the factor be bounded or preserve L².
-/
namespace Theory.Line
open MeasureTheory Complex CanonicalDomains SchwartzMap LineDeriv
open scoped InnerProductSpace ContDiff
noncomputable section

def WeakSlope (f d : ℝ → ℂ) : Prop :=
  ∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, deriv φ x * f x) = -(∫ x, φ x * d x)

theorem local_lp (f : H) : LocallyIntegrable (⇑f) volume :=
  (Lp.memLp f).locallyIntegrable (by norm_num)

theorem slope_of_graph {s : ℝ} {f p : H} (hs : s ≠ 0) (hp : (f,p) ∈ (P s (1:ℝ)).graph) :
    WeakSlope f (fun x => (-I * (s:ℂ))⁻¹ * p x) := by
  let c := (-I * (s:ℂ))⁻¹
  have hd : WeakDerivative (1:ℝ) f (c • p) := by
    apply (derivative_graph hs _ _ _).mp
    unfold c
    rw [smul_inv_smul₀ (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (ofReal_ne_zero.mpr hs))]
    exact hp
  intro φ hφ hK
  have hsφ : HasCompactSupport (fun x => star (φ x)) :=
    hK.comp_left (g := star) (star_zero _)
  let u : 𝓢(ℝ,ℂ) := hsφ.toSchwartzMap (Complex.conjCLE.contDiff.comp hφ)
  have du (x : ℝ) : (∂_{(1:ℝ)} u) x = star (deriv φ x) := by
    change deriv (fun y => star (φ y)) x = _
    exact ((hφ.differentiable (by simp) x).hasDerivAt.star).deriv
  have e := hd u
  rw [L2.inner_def,L2.inner_def] at e
  refine Eq.trans (integral_congr_ae ?_) (e.trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [(∂_{(1:ℝ)} u).coeFn_toLp two_ne_zero volume] with x hx
    change _ = ⟪((∂_{(1:ℝ)} u).toLp 2 volume) x,f x⟫_ℂ
    rw [hx,du,RCLike.inner_apply,← Complex.star_def,star_star,mul_comm]
  · filter_upwards [u.coeFn_toLp two_ne_zero volume,Lp.coeFn_smul c p] with x hx hy
    change ⟪(u.toLp 2 volume) x,(c • p) x⟫_ℂ = _
    rw [hx,hy,RCLike.inner_apply,← Complex.star_def,show u x = star (φ x) from rfl,star_star,
      Pi.smul_apply,smul_eq_mul,mul_comm]

variable {f d : ℝ → ℂ}

theorem WeakSlope.zero (h : WeakSlope f d) (hf : LocallyIntegrable f volume)
    (hd : LocallyIntegrable d volume) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    (∫ x, deriv φ x * f x + φ x * d x) = 0 := by
  have a : Integrable (fun x => deriv φ x * f x) volume :=
    hf.integrable_smul_left_of_hasCompactSupport (hφ.continuous_deriv (by simp)) hk.deriv
  have b : Integrable (fun x => φ x * d x) volume :=
    hd.integrable_smul_left_of_hasCompactSupport hφ.continuous hk
  rw [integral_add a b,h _ hφ hk,neg_add_cancel]

theorem WeakSlope.factor (h : WeakSlope f d) (hf : LocallyIntegrable f volume)
    (hd : LocallyIntegrable d volume) {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w)
    (he : ∀ᵐ x, deriv w x * f x + w x * d x = 0) :
    ∃ c : ℂ, ∀ᵐ x, w x * f x = c := by
  apply constant_of_weak_zero (hf.continuous_mul hw.continuous)
  intro g hg hk
  let φ (x : ℝ) := (g x : ℂ) * w x
  have hc : ContDiff ℝ ∞ φ := (Complex.ofRealCLM.contDiff.comp hg).mul hw
  have hs : HasCompactSupport φ :=
    (hk.comp_left (g := Complex.ofReal) Complex.ofReal_zero).mul_right
  refine Eq.trans (integral_congr_ae ?_) (h.zero hf hd hc hs)
  filter_upwards [he] with x hx
  have u := ((hg.differentiable (by simp) x).hasDerivAt.ofReal_comp.mul
    (hw.differentiable (by simp) x).hasDerivAt).deriv
  change deriv φ x = ↑(deriv g x) * w x + ↑(g x) * deriv w x at u
  rw [u,Complex.real_smul]
  unfold φ
  linear_combination - ↑(g x) * hx

theorem WeakSlope.identify (h : WeakSlope f d) (hd : LocallyIntegrable d volume)
    {F : ℝ → ℂ} (hF : ContDiff ℝ ∞ F) (he : ∀ᵐ x, f x = F x) :
    ∀ᵐ x, d x = deriv F x := by
  have dh := hF.continuous_deriv (by simp)
  apply ae_eq_of_integral_contDiff_smul_eq hd (dh.locallyIntegrable)
  intro g hg hk
  let φ := Complex.ofReal ∘ g
  have hc : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp hg
  have hs : HasCompactSupport φ := hk.comp_left Complex.ofReal_zero
  have a : Integrable (fun x => deriv φ x * F x) volume :=
    ((hc.continuous_deriv (by simp)).mul hF.continuous).integrable_of_hasCompactSupport
      hs.deriv.mul_right
  have b : Integrable (fun x => φ x * deriv F x) volume :=
    (hc.continuous.mul dh).integrable_of_hasCompactSupport hs.mul_right
  have z := compact_derivative (hc.mul hF) hs.mul_right
  have u : (∫ x, deriv φ x * F x + φ x * deriv F x) = 0 := by
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)) z
    exact ((hc.differentiable (by simp) x).hasDerivAt.mul
      (hF.differentiable (by simp) x).hasDerivAt).deriv.symm
  have w : (∫ x, deriv φ x * F x) = ∫ x, deriv φ x * f x := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  rw [integral_add a b,w,h φ hc hs,neg_add_eq_zero] at u
  simp only [Complex.real_smul]
  exact u

end
end Theory.Line
