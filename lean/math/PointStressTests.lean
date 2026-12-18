import math.PointStress

/-!
# Smooth compact tests for point stress and current

The weak monopole equation acts on arbitrary smooth covectors along the
worldline. Integration by parts on the line and uniqueness of distributions
give the same equation as the localized segment tests, in both directions.
-/
namespace Theory.PointStress
open MeasureTheory GeodesicVariation Curvature MetricMotion Matrix RayScreens
open scoped ContDiff
noncomputable section

def Weak (p q : ℝ → ℝ) :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ s, deriv φ s * p s + φ s * q s) = 0

private theorem weak_iff {p q v : ℝ → ℝ} (hp : ∀ x, HasDerivAt p (v x) x)
    (hv : Continuous v) (hq : Continuous q) : Weak p q ↔ ∀ s, v s = q s := by
  have cp := continuous_iff_continuousAt.mpr fun x => (hp x).continuousAt
  have e (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
      (∫ s, deriv φ s * p s + φ s * q s) = (∫ s, φ s • q s) - (∫ s, φ s • v s) := by
    have a : Integrable (deriv φ * p) :=
      ((hφ.continuous_deriv (by simp)).mul cp).integrable_of_hasCompactSupport hk.deriv.mul_right
    have b : Integrable (φ * q) :=
      (hφ.continuous.mul hq).integrable_of_hasCompactSupport hk.mul_right
    have k := integral_mul_deriv_eq_deriv_mul_of_integrable (u := φ) (v := p)
      (fun x _ => (hφ.differentiable (by simp) x).hasDerivAt) (fun x _ => hp x)
      ((hφ.continuous.mul hv).integrable_of_hasCompactSupport hk.mul_right) a
      ((hφ.continuous.mul cp).integrable_of_hasCompactSupport hk.mul_right)
    simp only [smul_eq_mul]
    calc
      _ = (∫ s, deriv φ s * p s) + (∫ s, φ s * q s) := integral_add a b
      _ = _ := by rw [k]; ring
  constructor
  · intro h
    have a : ∀ᵐ s, v s = q s := by
      apply ae_eq_of_integral_contDiff_smul_eq hv.locallyIntegrable hq.locallyIntegrable
      intro φ hφ hk
      exact (sub_eq_zero.mp ((e φ hφ hk).symm.trans (h φ hφ hk))).symm
    exact congrFun ((hv.ae_eq_iff_eq volume hq).mp a)
  intro h φ hφ hk
  rw [e φ hφ hk,funext h,sub_self]

theorem smooth_iff_segments {p q v : ℝ → ℝ} (hp : ∀ x, HasDerivAt p (v x) x)
    (hv : Continuous v) (hq : Continuous q) : Weak p q ↔ StationaryComponent p q := by
  rw [weak_iff hp hv hq]
  refine ⟨?_,euler hp hv hq⟩
  intro h a b _
  have cp := continuous_iff_continuousAt.mpr fun x => (hp x).continuousAt
  have cw : Continuous (weight a b) := by unfold weight; fun_prop
  have d (x : ℝ) : HasDerivAt (weight a b) (a+b-2*x) x := by
    unfold weight
    rw [show a+b-2*x = 1*(b-x) + (x-a)*(-1) by ring]
    exact ((hasDerivAt_id' x).sub_const a).mul ((hasDerivAt_id' x).const_sub b)
  have c : Continuous fun s => (a+b-2*s)*p s + weight a b s * q s := by fun_prop
  have i := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (fun x _ => (d x).mul (show HasDerivAt p (q x) x by rw [← h x]; exact hp x))
    (c.intervalIntegrable a b)
  simpa [weight] using i

variable {n : ℕ} (X : Vec n) (g gi F : ChartMatrix n) (m q : ℝ)

/-- Tests on the momentum and the sum of external and connection terms.
There is no derivative of the momentum in this assumption. -/
def SmoothBalance :=
  ∀ u i, Weak (fun s => m * path u (diff 0 X i) s)
    (fun s => q * path u (raised X gi F i) s - m * path u (correction X g gi i) s)

theorem equivalent : SmoothBalance X g gi F m q ↔ LocalBalance X g gi F m q := by
  unfold SmoothBalance LocalBalance
  apply forall_congr'
  intro u
  apply forall_congr'
  intro i
  rw [smooth_iff_segments (p := fun s => m * path u (diff 0 X i) s)
    (q := fun s => q * path u (raised X gi F i) s - m * path u (correction X g gi i) s)
    (v := fun s => m * path u (diff 0 (diff 0 X) i) s)
    (fun s => (path_derivative u _ s).const_mul m) (continuous_const.mul (path_continuous u _))
    ((continuous_const.mul (path_continuous u _)).sub
      (continuous_const.mul (path_continuous u _)))]
  have e (a b s : ℝ) :
      (a+b-2*s) * (m * path u (diff 0 X i) s) +
        weight a b s * (q * path u (raised X gi F i) s -
          m * path u (correction X g gi i) s) =
        stress X g gi m u i a b s + transfer X gi F q u i a b s := by
    unfold stress transfer
    ring
  simp only [StationaryComponent,e]

theorem smooth_lorentz (h : SmoothBalance X g gi F m q) :
    m • nabla X (leviCivita (smoothD n) g gi) 0 (diff 0 X) =
      q • (gi.map (pull X) *ᵥ (F.map (pull X) *ᵥ diff 0 X)) :=
  lorentz X g gi F m q ((equivalent X g gi F m q).mp h)

end
end Theory.PointStress
